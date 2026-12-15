import Proofs.KzgBatchInverse.ARMTest
import Proofs.KzgBatchInverse.Copy

namespace Crypto.Kzg.BatchInverse.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (copyTwo copy_two_words)
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

def saveInverse := span 80 4
def backJump := span 84 1
def copyBlock (k : Transfer) : List Instr :=
  let src := match k with | .product => 32#64 | _ => 0#64
  let dst := match k with | .inverse => 32#64 | _ => 0#64
  let base := match k with | .output => Reg.x24 | _ => Reg.sp
  [.ldp .W64 false .x9 .x10 (.Offset .sp src),
   .ldp .W64 false .x11 .x12 (.Offset .sp (src + 16#64)),
   .stp .W64 .x9 .x10 (.Offset base dst),.stp .W64 .x11 .x12 (.Offset base (dst + 16#64))]

def prefixCode : List Instr :=
  [.ldp .W64 false .x11 .x12 (.Offset .sp 0),.stp .W64 .x11 .x12 (.Offset .x9 0),
   .ldp .W64 false .x11 .x12 (.Offset .sp 16),.stp .W64 .x11 .x12 (.Offset .x9 16)]

theorem copy_bytes :
    savePrefix = prefixCode ∧ saveOutput = copyBlock .output ∧
    saveProduct = copyBlock .product ∧ saveInverse = copyBlock .inverse ∧
    backStep = saveInverse ++ backJump := by decide +kernel

def movedBlock (k : Transfer) (s : State) :=
  let w := readLimbs s.mem (k.source s.sp)
  let t := (((s.writeReg64 .x9 w.low).writeReg64 .x10 w.midLow).writeReg64 .x11 w.midHigh).writeReg64
    .x12 w.high
  (t.setMem (writeLimbs s.mem (k.dest s.sp (s.readReg64 .x24)) w)).setPC (s.pc + 16#64)

theorem block_effect (k : Transfer) (s : State) (aligned : s.spAligned = true)
    (r : ReadBlock s.mem (k.source s.sp))
    (w : WriteBlock s.mem (k.dest s.sp (s.readReg64 .x24))) :
    runDecoded (copyBlock k) s = movedBlock k s := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  cases k <;>
    simp (config := {decide := true}) [Transfer.source,Transfer.dest,State.readReg64,RegFile.read,
      BitVec.add_assoc] at a b c d e f g h <;>
    simp (config := {decide := true}) [copyBlock,movedBlock,Transfer.source,Transfer.dest,runDecoded,
      execInstWithSvc,execLdp,execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
      evalAddrMode,Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
      State.spAligned,aligned,readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c,d,e,f,g,h]

def prefixed (s : State) : State :=
  let w := readLimbs s.mem s.sp
  let t := (((s.writeReg64 .x11 w.low).writeReg64 .x12 w.midLow).writeReg64 .x11 w.midHigh).writeReg64
    .x12 w.high
  (t.setMem (writeLimbs s.mem (s.readReg64 .x9) w)).setPC (s.pc + 16#64)

private theorem preserved (m : Memory) (p q : BitVec 64)
    (sv : Region.Valid ⟨p,32⟩) (dv : Region.Valid ⟨q,32⟩)
    (sep : Region.Disjoint ⟨p,32⟩ ⟨q,32⟩) (off : Nat) (bound : off + 8 ≤ 32) :
    (copyTwo m p q).read64 (p + BitVec.ofNat 64 off) = m.read64 (p + BitVec.ofNat 64 off) := by
  rw [copy_two_words]
  apply load_same ⟨p,32⟩ sv off bound
  intro i hi
  have delta := caller_outside_delta ⟨q,32⟩ dv i (fun h => sep i ⟨hi,h⟩)
  exact writeWords_outside m q _ 2 i ((show 16 ≤ 32 by decide).trans delta)

theorem prefix_effect (s : State) (aligned : s.spAligned = true)
    (r : ReadBlock s.mem s.sp) (w : WriteBlock s.mem (s.readReg64 .x9))
    (sv : Region.Valid ⟨s.sp,32⟩) (dv : Region.Valid ⟨s.readReg64 .x9,32⟩)
    (sep : Region.Disjoint ⟨s.sp,32⟩ ⟨s.readReg64 .x9,32⟩) :
    runDecoded savePrefix s = prefixed s := by
  have u := preserved s.mem _ _ sv dv sep 16 (by decide)
  have v := preserved s.mem _ _ sv dv sep 24 (by decide)
  have c' : (copyTwo s.mem s.sp (s.readReg64 .x9)).canRead (s.sp+16#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.third]
  have d' : (copyTwo s.mem s.sp (s.readReg64 .x9)).canRead (s.sp+24#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.fourth]
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  rw [copy_bytes.1]
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [State.readReg64,RegFile.read,copyTwo] at u v e f g h c' d'
  simp (config := {decide := true}) [prefixCode,prefixed,runDecoded,execInstWithSvc,execLdp,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    State.spAligned,aligned,readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c',d',e,f,g,h,u,v]

end Crypto.Kzg.BatchInverse.ARM64
