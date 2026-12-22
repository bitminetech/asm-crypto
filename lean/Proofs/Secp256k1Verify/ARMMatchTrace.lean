import Proofs.Secp256k1Verify.ARMMatchReplay

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (Reads run_append)
open Sign.ARM64 (fetchWords reduction fetch_effect reduction_public fetch_public)

private theorem compare_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (rx : Reads s.mem (s.sp + 544#64)) (ry : Reads t.mem (t.sp + 544#64)) :
    decodedEvents compareR s = decodedEvents compareR t := by
  have a := rx 0
  have b := rx 1
  have c := rx 2
  have d := rx 3
  have e := ry 0
  have f := ry 1
  have g := ry 2
  have h := ry 3
  rw [sp] at a b c d
  simp [BitVec.add_assoc] at a b c d e f g h
  simp (config := {decide := true}) [compareR,addImm,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,execLdp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
    evalAddrMode,Memory.readSized,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,
    execCondSelect,execLogicalShift,evalLogical,State.setPState,pc,sp,a,b,c,d,e,f,g,h]

attribute [local irreducible] runDecoded decodedEvents

theorem CompareStart.paired {base s t} (h : CompareStart base s) (g : CompareStart base t)
    (sp : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    decodedEvents checkX s = decodedEvents checkX t := by
  have pc := h.pc.trans g.pc.symm
  have one := h.reduced
  have two := g.reduced
  have last := compare_public (s := runDecoded prefixX s) (t := runDecoded prefixX t)
    (by rw [one.pc,two.pc,pc]) (by rw [one.stack,two.stack,sp])
    (by rw [one.stack,one.memory];exact h.context.read_slot 544 (by decide))
    (by rw [two.stack,two.memory];exact g.context.read_slot 544 (by decide))
  have same : PublicRegisters [26] s t := ⟨pc,sp,by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact pool⟩
  have f := fetch_public 480 same h.live g.live (h.context.read_slot 480 (by decide)) (g.context.read_slot 480 (by decide))
  have first := (fetch_effect s 480 (h.context.read_slot 480 (by decide))).2.ready h.ready
  have second := (fetch_effect t 480 (g.context.read_slot 480 (by decide))).2.ready g.ready
  have red := reduction_public (f.2.restrict (selected := [26]) (by simp)) first second
  have eq := f.1
  change decodedEvents (prefixX ++ compareR) s = decodedEvents (prefixX ++ compareR) t
  rw [decodedEvents_append _ _ s,decodedEvents_append _ _ t,last,prefixX,decodedEvents_append _ _ s,decodedEvents_append _ _ t,eq,red]

end Crypto.Secp256k1.Verify.ARM64
