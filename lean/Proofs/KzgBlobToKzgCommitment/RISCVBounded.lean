import Proofs.KzgBlobToKzgCommitment.RISCVLimited
import Proofs.KzgBlobToKzgCommitment.RISCVHeaders
import Proofs.KzgG1Lincomb.RISCVLocal

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU Addr)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}

structure BoundedEntry (c : Invocation rom base s n)
    (st : TrustedSetup) (blob : Blob) (u : CPU) : Prop where
  call : AtCall c u
  args : LincombArgs base s u n
  setup : Setup (buffers s n) st (G1Lincomb.RISCV64.view (limited c u))
  parsed : Parsed (buffers s n) blob (G1Lincomb.RISCV64.view (limited c u))
  proof : G1Lincomb.RISCV64.Admission rom (nested (limited c u))

variable {st : TrustedSetup} {blob : Blob}

theorem bounded_entry (h : AtCall c u) (a : LincombArgs base s u n)
    (image : LinearImage c) {m : Arm64.Memory}
    (setup : Setup (buffers s n) st (G1Lincomb.RISCV64.view u))
    (data : Parsed (buffers s n) blob m)
    (stored : Prepared (buffers s n) m (G1Lincomb.RISCV64.view u)) :
    BoundedEntry c st blob u :=
  by
    have p := (data.keep h.ready stored.poly).restrict (loan c)
    have f := setup.restrict (loan c)
    have i := stored.inputs h.ready setup data
    refine ⟨h,a,f,p,admit_limited h a image (inputs f p ?_ ?_)⟩
    · change (Crypto.BlsFp6Mul.RISCV64.restrictMem (loan c) u.mem).read64 _ = _
      rw [Crypto.BlsFp6Mul.RISCV64.restricted_read64];exact i.count
    · change (Crypto.BlsFp6Mul.RISCV64.restrictMem (loan c) u.mem).read64 _ = _
      rw [Crypto.BlsFp6Mul.RISCV64.restricted_read64];exact i.size

theorem BoundedEntry.value {out : CPU} (e : BoundedEntry c st blob u)
    (r : G1Lincomb.RISCV64.Result (nested (limited c u)) out) :
    out.reg 10#5 = 0 ∧
    Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint (G1Lincomb.RISCV64.view out) (buffers s n).point.base) ∧
    reference n st blob = (0,some ⟨Crypto.BlsG1Compress.reference
      (Crypto.BlsG1Double.readPoint (G1Lincomb.RISCV64.view out) (buffers s n).point.base)⟩) := by
  have eq : (nested (limited c u)).req = (buffers s n).combination := limited_req e.args c
  have q := r.output
  rw [eq] at q
  exact compressed e.setup e.parsed e.call.fit q

variable {t v : CPU} {d : Invocation rom base t n} {other : TrustedSetup}

theorem bounded_pair (a : BoundedEntry c st blob u) (b : BoundedEntry d other blob v)
    (same : buffers s n = buffers t n) (stack : localStack s = localStack t)

    : ∃ x y es, G1Lincomb.RISCV64.LocalPath (nested (limited c u)) (limited c u) es x ∧
      G1Lincomb.RISCV64.LocalPath (nested (limited d v)) (limited d v) es y ∧
      es.length ≤ G1Lincomb.RISCV64.instructionBound 4096 ∧
      G1Lincomb.RISCV64.Result (nested (limited c u)) x ∧ G1Lincomb.RISCV64.Result (nested (limited d v)) y := by
  have eq : (nested (limited c u)).req = (buffers s n).combination := limited_req a.args c
  have eq' : (nested (limited d v)).req = (buffers t n).combination := limited_req b.args d
  have pubEq : G1Lincomb.RISCV64.Public (nested (limited c u)) (nested (limited d v)) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [eq,eq',same]
    · change G1Lincomb.RISCV64.layoutAt u = G1Lincomb.RISCV64.layoutAt v
      unfold G1Lincomb.RISCV64.layoutAt
      rw [a.call.stack,b.call.stack,stack]
    · exact a.args.pc.trans b.args.pc.symm
    · rw [eq]
      have p := b.parsed
      rw [← same] at p
      exact a.parsed.same p
  exact G1Lincomb.RISCV64.local_pair pubEq a.proof b.proof

#print axioms bounded_pair
#print axioms BoundedEntry.value
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
