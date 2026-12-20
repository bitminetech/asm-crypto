import Proofs.KzgVerifyBlobKzgProofBatch.ARMSerializeFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


structure Fixed (s u : State) : Prop where
  cfg : u.readReg64 .x19 = s.readReg64 .x19
  blobs : u.readReg64 .x20 = s.readReg64 .x20
  keys : u.readReg64 .x21 = s.readReg64 .x21
  proofs : u.readReg64 .x22 = s.readReg64 .x22
  scratch : u.readReg64 .x23 = s.readReg64 .x23
  out : u.readReg64 .x24 = s.readReg64 .x24
  count : u.readReg64 .x25 = s.readReg64 .x25

theorem Fixed.trans {s t u : State} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.proofs.trans a.proofs,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count⟩

theorem Preserves.baseRegs {s u : State} (a : Preserves s u) : Fixed s u :=
  ⟨a.cfg, a.blobs, a.keys, a.proofs, a.scratch, a.out, a.count⟩

namespace Copy.Setup

theorem fixed (proof : Bool) (s : State) :
    Fixed s (runDecoded (ops proof) s) := by
  cases proof <;> constructor <;> rfl

end Copy.Setup

namespace Records
open Crypto.BlsMillerLoop (Stack)
open Copy.Setup (out prepared)
variable {ctx : Context} {r : PointRow} {s u : State} {xs : Events}

theorem Transfer.fixed (h : Transfer ctx r s xs u) : Fixed s u := by
  rw [h.done]
  obtain ⟨_,start,_,_⟩ := h.entry.enter h.valid
  obtain ⟨_,_,_,_,same⟩ := Copy.copy48_effect _ _ start.rights
  have front : Fixed s (prepared r s) := Copy.Setup.fixed _ _
  exact ⟨(same .x19 (by decide) (by decide)).trans front.cfg,
    (same .x20 (by decide) (by decide)).trans front.blobs,
    (same .x21 (by decide) (by decide)).trans front.keys,
    (same .x22 (by decide) (by decide)).trans front.proofs,
    (same .x23 (by decide) (by decide)).trans front.scratch,
    (same .x24 (by decide) (by decide)).trans front.out,
    (same .x25 (by decide) (by decide)).trans front.count⟩

theorem Transfer.loop (h : Transfer ctx r s xs u) :
    u.readReg64 .x26 = s.readReg64 .x26 ∧ u.readReg64 .x28 = s.readReg64 .x28 := by
  rw [h.done]
  obtain ⟨_,start,_,_⟩ := h.entry.enter h.valid
  obtain ⟨_,_,_,_,same⟩ := Copy.copy48_effect _ _ start.rights
  have front (proof : Bool) :
      (runDecoded (Copy.Setup.ops proof) s).readReg64 .x26 = s.readReg64 .x26 ∧
      (runDecoded (Copy.Setup.ops proof) s).readReg64 .x28 = s.readReg64 .x28 := by
    cases proof <;> constructor <;> rfl
  exact ⟨(same .x26 (by decide) (by decide)).trans (front r.proof).1,(same .x28 (by decide) (by decide)).trans (front r.proof).2⟩

theorem Transfer.effect (h : Transfer ctx r s xs u)
    {l : Caller.Layout} {v : Input} {k : Stack}
    (space : Caller.Space l v k) (work : r.scratch = l.scratch v) :
    Caller.Effect l v k s.mem u.mem := by
  have area := Transcript.usable h.valid
  rw [work] at area
  apply space.slot (Nat.zero_le _) area
  intro q _ _ miss
  rw [← work] at miss
  have away : 48 ≤ (q - (Transcript.dest r).base).toNat :=
    Crypto.ARM64.Imported.caller_outside_delta _ (Transcript.usable h.valid).valid q miss
  rw [h.done]
  obtain ⟨_,start,_,ram⟩ := h.entry.enter h.valid
  obtain ⟨_,copyMem,_,_,_⟩ := Copy.copy48_effect _ _ start.rights
  rw [out,copyMem,ram,start.dst]
  rw [← Transcript.dest_base] at away
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 _ away

#print axioms Fixed.trans
#print axioms Preserves.baseRegs
#print axioms Copy.Setup.fixed
#print axioms Transfer.fixed
#print axioms Transfer.loop
#print axioms Transfer.effect
end Records
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
