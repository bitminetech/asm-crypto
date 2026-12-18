import Proofs.BlsAggregate.X86Publish
import Proofs.BlsAggregate.X86Restore
import Proofs.BlsG1InSubgroup.X86FieldNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved)
open Crypto.BlsG2Uncompress.X86_64 (CallerABI)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.ChaCha20.X86_64 (execute)

def linkArea (o : Cpu) : Region := ⟨o.regs.get .rsp,8⟩

structure FinishResources (o : Cpu) (a : Authority) : Prop where
  placed : Placed o
  auth : CodeAuthority instructions o.rip a
  code : ∀ {s}, Exit o s → loaded instructions o.rip s
  target : canonical (o.mem.readSize .q (o.regs.get .rsp)) = true
  link : (linkArea o).Valid
  separate : ∀ p, (linkArea o).Contains p → ¬(layoutAt o).area.Contains p ∧ ¬(output o).Contains p
  reads : ∀ i < 56, canonical ((layoutAt o).low+872#64+BitVec.ofNat 64 i) = true ∧
    a.readable ((layoutAt o).low+872#64+BitVec.ofNat 64 i)

structure Result (o t : Cpu) : Prop where
  abi : CallerABI o t
  platform : platformState t = platformState o
  statusEq : t.regs.get .rax = status (entries o)
  post : Post (layoutAt o) (output o) (entries o) (byteView o.mem) (byteView t.mem)

variable {o b s t u : Cpu} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {a d : Authority}

omit [FeatureProfile] in
theorem saved_valid (v : Placed o) : (entrySaved o).Valid := by
  have valid : (layoutAt o).savedArea.Valid := v.good.extent _ _ (by
    simp only [layoutAt,Stack.bytes];decide)
  rw [v.good.saved_eq] at valid
  exact valid

omit [FeatureProfile] in
theorem Exit.ready (h : Exit o t) (r : FinishResources o a) : ReturnReady o t := by
  have eq := read_word_of_frame (before := o.mem) (after := t.mem) r.link (fun p hit =>
    h.result.post.frame p (r.separate p hit).1 (r.separate p hit).2) 0 (by change 0 + 8 ≤ 8;decide)
  simp only [linkArea,BitVec.add_zero] at eq
  refine ⟨h.stack,h.live,r.target,eq,saved_valid r.placed,?_⟩
  intro p hit
  have same := h.result.savedEq p (by rw [r.placed.good.saved_eq];exact hit)
  simpa [savedMemory,byteView,Arm64.Memory.ofFn] using same

theorem finish (r : FinishResources o a) {e} (path : Path hasADX o.rip a o e t) (h : Exit o t) :
    Path hasADX o.rip a o (e ++ parentTrace restore t) (execute restore t) ∧ Result o (execute restore t) := by
  have z := restore_effect o t (h.ready r)
  have run := path.append (.parent (fragment_replay (off := 438) (ops := restore) (by decide +kernel)
    h.pc (r.code h) r.auth (restore_data t a h.live (by rw [h.stack];exact r.reads)) z.live))
  exact ⟨run,⟨z.stack,z.pc,z.saved,z.live⟩,run.platform,z.status.trans h.result.statusEq,
    by rw [z.memory];exact h.result.post⟩

#print axioms saved_valid
#print axioms Exit.ready
#print axioms finish

end Crypto.BlsAggregate.X86_64
