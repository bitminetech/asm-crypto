import Proofs.KzgBlobToKzgCommitment.X86Admission
import Proofs.KzgBlobToKzgCommitment.X86Headers
import Proofs.KzgG1Lincomb.X86Local

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.X86_64
open Crypto.Baseline (Address Region)
open X86
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

structure LinearEntry (c : Invocation rom profile base s n)
    (st : TrustedSetup) (blob : Blob) (u : Cpu) : Prop where
  call : AtCall c u
  args : LincombArgs base s u n
  setup : Setup (buffers s n) st (G1Lincomb.X86_64.view u)
  parsed : Parsed (buffers s n) blob (G1Lincomb.X86_64.view u)
  proof : G1Lincomb.X86_64.Admission rom (nested profile c.authority u)

variable {st : TrustedSetup} {blob : Blob}

theorem linear_entry (h : AtCall c u) (a : LincombArgs base s u n)
    (image : CombinationLoaded c) {m : Arm64.Memory}
    (setup : Setup (buffers s n) st (G1Lincomb.X86_64.view u))
    (data : Parsed (buffers s n) blob m)
    (stored : Prepared (buffers s n) m (G1Lincomb.X86_64.view u)) :
    LinearEntry c st blob u :=
  ⟨h,a,setup,data.keep h.ready stored.poly,admit_combination h a image
    (stored.inputs h.ready setup data)⟩

theorem LinearEntry.value {out : Cpu} (e : LinearEntry c st blob u)
    (r : G1Lincomb.X86_64.Result (nested profile c.authority u) out) :
    out.regs.get .rax = 0 ∧
    Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint (G1Lincomb.X86_64.view out) (buffers s n).point.base) ∧
    reference n st blob = (0,some ⟨Crypto.BlsG1Compress.reference
      (Crypto.BlsG1Double.readPoint (G1Lincomb.X86_64.view out) (buffers s n).point.base)⟩) := by
  have eq : (nested profile c.authority u).req = (buffers s n).combination := e.args.request
  have q := r.output
  rw [eq] at q
  exact compressed e.setup e.parsed e.call.fit q

variable {t v : Cpu} {d : Invocation rom profile base t n} {other : TrustedSetup}

theorem linear_pair (a : LinearEntry c st blob u) (b : LinearEntry d other blob v)
    (same : buffers s n = buffers t n) (stack : localStack s = localStack t)

    : ∃ x y es, G1Lincomb.X86_64.LocalPath (nested profile c.authority u) u es x ∧
      G1Lincomb.X86_64.LocalPath (nested profile d.authority v) v es y ∧
      es.length ≤ G1Lincomb.X86_64.instructionBound 4096 ∧
      G1Lincomb.X86_64.Result (nested profile c.authority u) x ∧ G1Lincomb.X86_64.Result (nested profile d.authority v) y := by
  have eq : (nested profile c.authority u).req = (buffers s n).combination := a.args.request
  have eq' : (nested profile d.authority v).req = (buffers t n).combination := b.args.request
  have pubEq : G1Lincomb.X86_64.Public (nested profile c.authority u) (nested profile d.authority v) := by
    refine ⟨?_,?_,?_,rfl,?_⟩
    · rw [eq,eq',same]
    · change G1Lincomb.X86_64.layoutAt u = G1Lincomb.X86_64.layoutAt v
      unfold G1Lincomb.X86_64.layoutAt
      rw [a.call.stack,b.call.stack,stack]
    · exact a.args.pc.trans b.args.pc.symm
    · rw [eq]
      have p := b.parsed
      rw [← same] at p
      exact a.parsed.same p
  exact G1Lincomb.X86_64.local_pair pubEq a.proof b.proof

#print axioms linear_pair
#print axioms LinearEntry.value
end Crypto.Kzg.BlobToKzgCommitment.X86_64
