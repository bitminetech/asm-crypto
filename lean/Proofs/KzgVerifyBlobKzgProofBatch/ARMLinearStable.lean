import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearPair

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.Poly1305.ARM64 (run_append)

structure Stable (s t : State) : Prop where
  cfg : t.readReg64 .x19 = s.readReg64 .x19
  blobs : t.readReg64 .x20 = s.readReg64 .x20
  keys : t.readReg64 .x21 = s.readReg64 .x21
  proofs : t.readReg64 .x22 = s.readReg64 .x22
  scratch : t.readReg64 .x23 = s.readReg64 .x23
  out : t.readReg64 .x24 = s.readReg64 .x24
  count : t.readReg64 .x25 = s.readReg64 .x25

theorem Stable.trans {s t u : State} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.proofs.trans a.proofs,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count⟩

theorem frontStable (l : Linear) (s : State) (g : Read l s) :
    Stable s (runDecoded (fetch l) s) := by
  obtain ⟨align,first,second,third⟩ := g
  simp [State.spAligned] at align
  constructor <;> simp (config := {decide := true}) [runDecoded,fetch,move,execInstWithSvc,execLdr,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,first,second,third]

theorem backStable (s : State) (g : Store s) :
    Stable s (runDecoded (store ++ arrange) s) := by
  obtain ⟨first,second⟩ := g
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first second
  constructor <;> simp (config := {decide := true}) [runDecoded,store,arrange,move,execInstWithSvc,execStr,
    execAddSubImm,execMoveWide,execAddSubShift,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,first,second,BitVec.add_assoc]

theorem enteredStable (l : Linear) (p : Placement) (base : BitVec 64) (s : State) :
    Stable s (Calls.entered p (call l) base s) := by
  constructor <;> rfl

#print axioms enteredStable

theorem launchStable (l : Linear) (p : Placement) (base : BitVec 64) (s : State) (read : Read l s) (write : Store (runDecoded (fetch l) s)) :
    Stable s (launch l p base s) := by
  have a := frontStable l s read
  have b := backStable (runDecoded (fetch l) s) write
  rw [launch,ops,List.append_assoc,run_append]
  exact (a.trans b).trans (enteredStable l p base _)

#print axioms Stable.trans
#print axioms frontStable
#print axioms backStable
#print axioms launchStable
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Baseline (Region)
open Records (Context Events)
open Arm64 (State)

theorem Run.stable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s u : State} {a : Batch} {trace : Trace} (h : Run ctx rom l r n a s trace u) :
    LinearArgs.Stable s u := by
  cases h with
  | mk site inputs path =>
    have head : LinearArgs.Stable s site.cpu := by
      rw [site.atCall]
      exact LinearArgs.launchStable _ _ _ _ site.start.read site.start.write
    exact head.trans ⟨path.returned.saved 2,
    path.returned.saved 3,
    path.returned.saved 4,
    path.returned.saved 5,
    path.returned.saved 6,
    path.returned.saved 7,
    path.returned.saved 8⟩

#print axioms Run.stable
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
