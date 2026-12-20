import Proofs.KzgBlobToPoly.X86Parser
import Proofs.KzgVerifyKzgProof.X86Point

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256 (stackRegion)
variable (p : Entry l v base fast auth a) (h : Launched l v base fast a s c)

include h in
theorem Launched.scalar_stack : Crypto.Kzg.FrFromBytes.X86_64.ownedStack s = stackRegion (stack a).child 136 := by
  change (⟨s.regs.get .rsp - 136#64,136⟩ : Region) = _
  rw [h.sp]
  rfl

include h in
theorem Launched.scalar_input (q : c.scalar) : Crypto.Kzg.FrFromBytes.X86_64.inputRegion s = l.source c.source := by
  change (⟨s.regs.get .rdi,32⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.1] <;> rfl

include h in
theorem Launched.scalar_output (q : c.scalar) :
    Crypto.Kzg.FrFromBytes.X86_64.outputRegion s = l.worker.slot c.slot := by
  rw [VerifyImpl.Layout.at_slot]
  change (⟨s.regs.get .rsi,32⟩ : Region) = _
  rcases q with rfl | rfl <;> rw [h.actual.2] <;> rfl

include h p in
theorem Launched.scalar_bytes (q : c.scalar) :
    digestAt (memory s) (s.regs.get .rdi) = c.fieldBytes v := by
  have old := h.step.trail.data p.inputs p.data.data
  rcases q with rfl | rfl
  · rw [h.actual.1];exact old.z
  · rw [h.actual.1];exact old.y

include h in
theorem Launched.wide :
    Crypto.Kzg.FrFromDigest.X86_64.wideStack s = stackRegion (stack a).body 144 := by
  change (⟨s.regs.get .rsp - 136#64,144⟩ : Region) = _
  rw [h.sp]
  change (⟨(stack a).body - 8#64 - 136#64,144⟩ : Region) = _
  rw [BitVec.sub_sub]
  rfl

include h p in
theorem Launched.scalar_bounds : (Crypto.Kzg.FrFromDigest.X86_64.wideStack s).Valid ∧ Within (Crypto.Kzg.FrFromDigest.X86_64.wideStack s) (stack a).full := by
  let k : Stack := ⟨(stack a).sp,56,0,3760⟩
  have st : Crypto.Kzg.FrFromDigest.X86_64.wideStack s = stackRegion k.child 144 := by
    rw [h.wide,Stack.child,show k.link = 0 by rfl]
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.sub_zero]
    rfl
  have room : k.fits := p.inputs.room
  have fit : 144 ≤ k.depth := by change 144 ≤ 3760;decide
  rw [st]
  exact ⟨Stack.child_valid room fit, Stack.child_in room fit⟩

include h p in
theorem Launched.scalar_separated (q : c.scalar) :
    (Crypto.Kzg.FrFromDigest.X86_64.wideStack s).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.inputRegion s) ∧
    (Crypto.Kzg.FrFromBytes.X86_64.outputRegion s).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.inputRegion s) ∧
    (Crypto.Kzg.FrFromDigest.X86_64.wideStack s).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.outputRegion s) := by
  rw [h.scalar_input q,h.scalar_output q]
  have worker := p.inputs.outer h.step.room
  have inside := (h.scalar_bounds p).2
  exact ⟨fun x hit => p.inputs.inputs c.source x ⟨inside x hit.1,hit.2⟩,
    fun x hit => p.inputs.valid.stable c.source x ⟨hit.2,p.inputs.valid.area_in h.step.room x
      ((p.inputs.valid.worker h.step.room).inside c.slot x hit.1)⟩,
    fun x hit => worker.saved c.slot x ⟨inside x hit.1,hit.2⟩⟩

#print axioms Launched.scalar_stack
#print axioms Launched.scalar_input
#print axioms Launched.scalar_output
#print axioms Launched.scalar_bytes
#print axioms Launched.wide
#print axioms Launched.scalar_bounds
#print axioms Launched.scalar_separated

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
