import Proofs.Secp256k1Verify.ARMInvocation

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

open Crypto.ARM64.Imported (canWrite_cells_eq)
attribute [local irreducible] initialKey request framed tested

structure Crossing (base : BitVec 64) (s t : State) : Prop where
  owner : Invocation base s
  stack : t.sp = localSP s
  digest : t.readReg64 .x20 = s.readReg64 .x1
  signature : t.readReg64 .x21 = s.readReg64 .x2
  output : t.readReg64 .x22 = s.readReg64 .x3
  pool : t.readReg64 .x26 = base + 4792#64
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running
  test : decodedValue (LiftX.lift (initialKey s)) (t.readReg64 .x0) t.mem (localSP s)
  pc : t.pc = if t.readReg64 .x0 = 0#64 then base + 68#64 else base + 768#64
  stable : Stable (framed s).mem t.mem (localSP s) 928
  context : ScalarContext base (localSP s) (base + 4792#64) t

variable {base ev q} {s t : State}

theorem Invocation.saved (h : Invocation base s)
    (same : Stable (framed s).mem t.mem (localSP s) 928) :
    Spills (framed s).mem t.mem (s.sp - 96#64) (s.readReg64 .x3) 96 :=
  ⟨same.range h.spillsClear,h.spillsOut⟩

theorem Invocation.output_write (h : Invocation base s)
    (same : Stable (framed s).mem t.mem (localSP s) 928) :
    t.mem.canWrite (s.readReg64 .x3) 8 = true := by
  have clear : ClearRange (localSP s) 928 (s.readReg64 .x3) 8 :=
    ClearRange.region h.outputArea.valid h.outWork
  rw [canWrite_cells_eq _ _ _ _ (same.range clear)]
  exact h.writable

theorem Invocation.afterLift (h : Invocation base s) (p : Decoded base s ev t) :
    ScalarContext base (localSP s) (base + 4792#64) t :=
  h.context.transfer p.update.outside (p.window h.context.point.mul.window)

theorem Invocation.keyStart (h : Invocation base s) (p : Decoded base s ev t) :
    KeyStart base t :=
  ⟨p.result.pc,p.result.live,(h.afterLift p).point.code⟩

theorem Invocation.cross (h : Invocation base s) (p : Decoded base s ev t) :
    Crossing base s (tested t) := by
  have v := p.result
  have mem : (tested t).mem = t.mem := by rw [test_eq];rfl
  have reg (k : Reg) : (tested t).readReg64 k = t.readReg64 k := by rw [test_eq];rfl
  have same : Stable (framed s).mem (tested t).mem (localSP s) 928 := by
    rw [mem]
    exact p.update.outside
  refine ⟨h,?_,(reg _).trans v.digest,(reg _).trans v.signature,(reg _).trans v.output,(reg _).trans v.order,
    (reg _).trans v.platform,by rw [test_eq];exact v.live,?_,?_,same,?_⟩
  · rw [test_eq];exact v.stack
  · rw [reg,mem];exact v.test
  · rw [reg,test_eq]
    simp only [State.setPC]
    rw [v.pc]
    by_cases valid : t.readReg64 .x0 = 0#64 <;> simp only [valid,↓reduceIte,BitVec.add_assoc] <;> rfl
  · exact h.context.transfer same (by rw [mem];exact p.window h.context.point.mul.window)

theorem Crossing.accept (h : Crossing base s t)
    (valid : LiftX.lift (initialKey s) = some q) : BeforeScan base (request s) q t := by
  have z := h.test
  rw [valid,decodedValue] at z
  refine ⟨⟨?_,?_,?_,?_,h.pool,h.live⟩,?_,?_⟩
  · rw [h.stack,h.pool];exact h.context
  · rw [h.stack];exact h.owner.grants.transfer h.stable
  · rw [request];exact h.digest
  · rw [request];exact h.signature
  · rw [h.pc,if_pos z.1]
  · rw [h.stack,BitVec.add_zero];exact ⟨z.2.x,z.2.y,z.2.z⟩

theorem Crossing.reject (h : Crossing base s t)
    (invalid : LiftX.lift (initialKey s) = none) : Ready base s t none := by
  have z := h.test
  rw [invalid,decodedValue] at z
  exact ⟨⟨h.owner.initial,h.stack,h.platform,h.live,h.owner.saved h.stable,
    h.context.point.code⟩,by rw [h.pc,z,if_neg (by decide)],z⟩

end Crypto.Secp256k1.Verify.ARM64
