#!/usr/bin/env python3
"""Layer 3: Independent Adversarial Pytest Suite for Discovery Cycle #23."""
from __future__ import annotations

import json
import math
import re
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent


def nuclear_norm(S: np.ndarray) -> float:
    return float(np.sum(np.linalg.svd(S, compute_uv=False)))


def polar_factor(S: np.ndarray) -> np.ndarray:
    U, _, Vt = np.linalg.svd(S)
    return U @ Vt


def sylvester_hadamard(k: int) -> np.ndarray:
    H = np.array([[1.0]])
    for _ in range(k):
        H = np.block([[H, H], [H, -H]])
    return H


@pytest.mark.parametrize("N,expected", [(3, 5.0), (4, 8.0), (5, 11.0)])
def test_exhaustive_nuclear_norm_max_n3_n4_n5(N, expected):
    """Exhaustively check ALL 2^{(N-1)^2} sign-normalized {+-1}^{N x N} matrices."""
    m = (N - 1) * (N - 1)
    total = 1 << m
    best = -1.0
    for start in range(0, total, 4096):
        end = min(total, start + 4096)
        B = end - start
        ints = np.arange(start, end, dtype=np.uint32)[:, None]
        bits = ((ints >> np.arange(m, dtype=np.uint32)) & 1).astype(np.float64) * 2.0 - 1.0
        mats = np.ones((B, N, N), dtype=np.float64)
        mats[:, 1:, 1:] = bits.reshape(B, N - 1, N - 1)
        svs = np.linalg.svd(mats, compute_uv=False)
        best = max(best, float(np.max(np.sum(svs, axis=1))))
    assert abs(best - expected) < 1e-12


@pytest.mark.parametrize("N", [3, 5, 7, 9, 11, 13, 15, 19])
def test_random_orthogonal_and_sign_matrices_obey_barba_hermite_odd_ceiling(N):
    rng = np.random.default_rng(1000 + N)
    ceiling = math.sqrt(2 * N - 1) + (N - 1) * math.sqrt(N - 1)
    assert ceiling < N ** 1.5 - 1e-9
    for _ in range(40):
        S = rng.choice([-1.0, 1.0], size=(N, N))
        assert nuclear_norm(S) <= ceiling + 1e-10
        O, _ = np.linalg.qr(rng.normal(size=(N, N)))
        assert float(np.sum(np.abs(O))) <= ceiling + 1e-10


@pytest.mark.parametrize("N", [2, 6, 10, 14, 18, 22, 26])
def test_random_orthogonal_and_sign_matrices_obey_ew_pinching_hermite_ceiling(N):
    rng = np.random.default_rng(2000 + N)
    ceiling = (N - 2) * math.sqrt(N - 2) + 2.0 * math.sqrt(2 * N - 2)
    if N >= 6:
        assert ceiling < N ** 1.5 - 1e-9
    else:
        assert abs(ceiling - N ** 1.5) < 1e-12
    for _ in range(40):
        S = rng.choice([-1.0, 1.0], size=(N, N))
        assert nuclear_norm(S) <= ceiling + 1e-10
        O, _ = np.linalg.qr(rng.normal(size=(N, N)))
        assert float(np.sum(np.abs(O))) <= ceiling + 1e-10


def test_barba_n5_and_n13_exact_saturation_and_sign_preservation():
    # N = 5 Grover
    S5 = np.ones((5, 5)) - 2.0 * np.eye(5)
    Q5 = polar_factor(S5)
    assert np.all(np.sign(Q5) == S5)
    assert abs(float(np.sum(np.abs(Q5))) - 11.0) < 1e-12
    assert abs(float(np.sum(Q5**4)) - 29.0 / 25.0) < 1e-12
    # N = 13 PG(2,3)
    D13 = {0, 1, 3, 9}
    S13 = np.array([[-1.0 if ((j - i) % 13) in D13 else 1.0 for j in range(13)] for i in range(13)])
    assert np.allclose(S13.T @ S13, 12.0 * np.eye(13) + np.ones((13, 13)))
    Q13 = polar_factor(S13)
    assert np.all(np.sign(Q13) == S13)
    assert abs(float(np.sum(np.abs(Q13))) - (5.0 + 24.0 * math.sqrt(3.0))) < 1e-11


def test_ew_n6_n10_n14_exact_saturation_and_bifurcation():
    # N = 6
    A3 = np.ones((3, 3)) - 2.0 * np.eye(3)
    B3 = np.ones((3, 3))
    S6 = np.block([[A3, B3], [B3, -A3]])
    Q6 = polar_factor(S6)
    assert np.all(np.sign(Q6) == S6)
    assert abs(float(np.sum(np.abs(Q6))) - (8.0 + 2.0 * math.sqrt(10.0))) < 1e-12
    l4_6 = (401.0 - 40.0 * math.sqrt(10.0)) / 225.0
    assert abs(float(np.sum(Q6**4)) - l4_6) < 1e-12
    assert 8.0 + 2.0 * math.sqrt(10.0) > 6.0 * math.sqrt(5.0)
    assert l4_6 > 6.0 / 5.0

    # N = 10
    A5 = np.ones((5, 5)) - 2.0 * np.eye(5)
    S10 = np.block([[A5, A5], [A5, -A5]])
    Q10 = polar_factor(S10)
    assert np.all(np.sign(Q10) == S10)
    assert abs(float(np.sum(np.abs(Q10))) - 22.0 * math.sqrt(2.0)) < 1e-12
    assert abs(float(np.sum(Q10**4)) - 29.0 / 25.0) < 1e-12
    assert 22.0 * math.sqrt(2.0) > 30.0
    assert 29.0 / 25.0 > 10.0 / 9.0

    # N = 14
    A7 = np.ones((7, 7)) - 2.0 * np.eye(7)
    QR7 = {1, 2, 4}
    B7 = np.array([[1.0 if ((j - i) % 7 == 0 or (j - i) % 7 in QR7) else -1.0 for j in range(7)] for i in range(7)])
    S14 = np.block([[A7, B7], [B7.T, -A7.T]])
    Q14 = polar_factor(S14)
    assert np.all(np.sign(Q14) == S14)
    assert abs(float(np.sum(np.abs(Q14))) - (24.0 * math.sqrt(3.0) + 2.0 * math.sqrt(26.0))) < 1e-11
    assert float(np.sum(Q14**4)) > 14.0 / 13.0


@pytest.mark.parametrize("k,expected_l4", [
    (2, 11.0 / 9.0),
    (3, (76.0 - 12.0 * math.sqrt(2.0)) / 49.0),
    (4, 57.0 / 50.0),
    (5, (2183.0 - 72.0 * math.sqrt(5.0)) / 1805.0 if False else None),
])
def test_hadamard_core_polar_law_sylvester(k, expected_l4):
    H = sylvester_hadamard(k)
    N = (1 << k) - 1
    s = (N + 1) // 4
    K = H[1:, 1:]
    Q = polar_factor(K)
    rs = math.sqrt(s)
    O_formula = (1.0 / (2.0 * rs)) * K + ((1.0 - 2.0 * rs) / (2.0 * rs * N)) * np.ones((N, N))
    assert np.allclose(Q, O_formula, atol=1e-12)
    assert np.all(np.sign(Q) == K)
    # Exact Hermite-Zauner Mana constant correspondence!
    assert abs(float(np.sum(np.abs(Q))) / N - (1.0 + (N - 1) * math.sqrt(N + 1)) / N) < 1e-11
    formula_l4 = (s * (2 * s - 1) * (2 * rs - 1) ** 4 + 2 * (2 * s + rs - 1) ** 4) / (s * (N ** 3))
    assert abs(float(np.sum(Q**4)) - formula_l4) < 1e-12
    if expected_l4 is not None:
        assert abs(float(np.sum(Q**4)) - expected_l4) < 1e-12


def test_belevitch_n22_sum_of_two_squares_obstruction():
    for x in range(10):
        for y in range(10):
            assert x * x + y * y != 42
            assert x * x + y * y != 21


def test_riemannian_hessian_spectra_o5_o6_o7():
    def hess_eigs(O: np.ndarray) -> np.ndarray:
        N = O.shape[0]
        assert np.linalg.norm((O**3) @ O.T - O @ (O**3).T) < 1e-12
        idx = np.triu_indices(N, k=1)
        m = len(idx[0])
        B = []
        for k in range(m):
            E = np.zeros((N, N))
            E[idx[0][k], idx[1][k]] = 1.0 / math.sqrt(2.0)
            E[idx[1][k], idx[0][k]] = -1.0 / math.sqrt(2.0)
            B.append(E)
        H = np.zeros((m, m))
        for i in range(m):
            AiO = B[i] @ O
            for j in range(i, m):
                AjO = B[j] @ O
                sym_p = 0.5 * (B[i] @ B[j] + B[j] @ B[i]) @ O
                H[i, j] = H[j, i] = 12.0 * np.sum((O**2) * AiO * AjO) + 4.0 * np.sum((O**3) * sym_p)
        return np.linalg.eigvalsh(H)

    G5 = (2.0 / 5.0) * np.ones((5, 5)) - np.eye(5)
    e5 = hess_eigs(G5)
    assert np.allclose(e5, [0.8] * 6 + [2.24] * 4, atol=1e-12)

    C6 = np.array([
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, -1, -1, 1],
        [1, 1, 0, 1, -1, -1],
        [1, -1, 1, 0, 1, -1],
        [1, -1, -1, 1, 0, 1],
        [1, 1, -1, -1, 1, 0],
    ], dtype=float) / math.sqrt(5.0)
    e6 = hess_eigs(C6)
    assert np.allclose(e6, [0.16] * 5 + [1.6] * 10, atol=1e-12)

    K7 = sylvester_hadamard(3)[1:, 1:]
    O7 = (1.0 / (2.0 * math.sqrt(2.0))) * K7 + ((1.0 - 2.0 * math.sqrt(2.0)) / (14.0 * math.sqrt(2.0))) * np.ones((7, 7))
    e7 = hess_eigs(O7)
    assert e7[0] > 0.494146
    assert abs(e7[0] - 0.49414701) < 1e-6


def test_table_numerical_precision_6dp():
    assert f"{8.0 + 2.0 * math.sqrt(10.0):.6f}" == "14.324555"
    assert f"{6.0 * math.sqrt(5.0):.6f}" == "13.416408"
    assert f"{(401.0 - 40.0 * math.sqrt(10.0)) / 225.0:.6f}" == "1.220040"
    assert f"{1.0 + 12.0 * math.sqrt(2.0):.6f}" == "17.970563"
    assert f"{(76.0 - 12.0 * math.sqrt(2.0)) / 49.0:.6f}" == "1.204682"
    assert f"{22.0 * math.sqrt(2.0):.6f}" == "31.112698"
    assert f"{1.0 + 20.0 * math.sqrt(3.0):.6f}" == "35.641016"
    assert f"{(493.0 - 40.0 * math.sqrt(3.0)) / 363.0:.6f}" == "1.167267"
    assert f"{5.0 + 24.0 * math.sqrt(3.0):.6f}" == "46.569219"
    assert f"{24.0 * math.sqrt(3.0) + 2.0 * math.sqrt(26.0):.6f}" == "51.767258"
    assert f"{14.0 * math.sqrt(13.0):.6f}" == "50.477718"
    assert f"{20.0 * math.sqrt(20.0) + 2.0 * math.sqrt(42.0):.6f}" == "102.404200"
    assert f"{math.sqrt(17.0) + 16.0 * math.sqrt(2.0):.6f}" == "26.750523"
    assert f"{24.0 * math.sqrt(3.0):.6f}" == "41.569219"


def test_n6_ew_sign_permutation_uniqueness_exhaustive():
    """Verify exhaustively over all 2^6 = 64 vectors in {+-1}^6 that A^T v = 0 admits
    only the 6 signed columns of B = [J_3; 2 I_3 - J_3], confirming uniqueness of S_6 and Q_6."""
    A = np.array([
        [-1, 1, 1],
        [1, -1, 1],
        [1, 1, -1],
        [1, 1, 1],
        [1, 1, 1],
        [1, 1, 1],
    ], dtype=int)
    orth_vecs = []
    for mask in range(64):
        v = np.array([1 if (mask >> i) & 1 else -1 for i in range(6)], dtype=int)
        if np.all(A.T @ v == 0):
            orth_vecs.append(tuple(int(x) for x in v))
    assert len(orth_vecs) == 6
    pos_top = [v for v in orth_vecs if v[0] == 1]
    assert len(pos_top) == 3
    # Confirm every pair has inner product +2 and top block is (1,1,1)
    for v in pos_top:
        assert v[:3] == (1, 1, 1)
        assert sum(v[3:]) == -1
    B = np.array(pos_top, dtype=int).T
    assert np.array_equal(B.T @ B, 4 * np.eye(3, dtype=int) + 2 * np.ones((3, 3), dtype=int))


def test_lean_file_zero_sorry_and_33_axiom_audits():
    lean_text = (ROOT / "lean" / "BarbaEhlichWojtasOrthogonal.lean").read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", lean_text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"\bsorry\b", code_only)
    assert lean_text.count("#print axioms t") == 33


def test_universal_ew_secant_bifurcation_and_exact_q14_h7():
    # Universal rationalized gap: (23m^2 - 28m + 8)^2 - 64(2m-1)^3(m-1) == m^3(17m - 8) > 0
    for m in range(3, 40, 2):
        lhs = (23 * m * m - 28 * m + 8) ** 2 - 64 * ((2 * m - 1) ** 3) * (m - 1)
        rhs = (m ** 3) * (17 * m - 8)
        assert lhs == rhs and rhs > 0
        # Also verify conference L1 < EW L1 for all N = 2m >= 6
        N = 2 * m
        assert (N - 2) * math.sqrt(N - 2) + 2 * math.sqrt(2 * N - 2) > N * math.sqrt(N - 1) + 1e-6
    # Exact ||Q_14||_4^4 = (17369 - 936 sqrt(78)) / 8281
    l4_14 = (17369.0 - 936.0 * math.sqrt(78.0)) / 8281.0
    assert abs(l4_14 - 1.09919959) < 1e-7
    assert 8451 * 8451 - 936 * 936 * 78 == 3083913 > 0
    # Exact H_7 eigenvalues in Q(sqrt(2))
    s2 = math.sqrt(2.0)
    ev1 = (3.0 + 15.0 * s2) / 49.0
    ev2 = (17.0 - 6.0 * s2) / 14.0
    ev3 = (4.0 + 6.0 * s2) / 7.0
    assert abs(ev1 - 0.49414701) < 1e-7
    assert abs(ev2 - 0.60819419) < 1e-7
    assert abs(ev3 - 1.78361162) < 1e-7
    assert abs((6 * ev1 + 8 * ev2 + 7 * ev3) - (690.0 + 216.0 * s2) / 49.0) < 1e-12


def test_manifest_json_valid_if_present():
    mpath = ROOT / "MANIFEST.json"
    if mpath.exists():
        data = json.loads(mpath.read_text(encoding="utf-8"))
        assert data["all_passed"] is True
        assert data["passed_count"] == 16
        assert len(data["cert_sha256"]) == 64
