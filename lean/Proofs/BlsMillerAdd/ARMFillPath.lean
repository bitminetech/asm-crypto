import Proofs.BlsMillerAdd.ARMFrameTrace
import Proofs.BlsMillerAdd.ARMStage
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.BlsFp12CyclotomicPow.ARMZeroTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace replay_main)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsG1Neg.ARM64 (pairCode WordGrants series_events pairEventsSeries)
open Crypto.BlsG2Double.ARM64 (observed)
open Crypto.BlsFp12CyclotomicPow.ARM64 (zeroPair writeZeroEvents zero_prefix_trace)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

variable {base : Word} {s t : State} {l : Layout}

private theorem zeros (s : State)
    (w : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x23 + 240#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (zeroPairs 240 3) s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] ++
        writeZeroEvents 3 (s.pc+4#64) s.sp (s.readReg64 .x23 + 240#64) := by
  let head := addImm .x12 .x23 240
  let mid := runDecoded [head] s
  have ptr : pairTarget mid = s.readReg64 .x23 + 240#64 := by
    simp (config := {decide := true}) [mid,head,addImm,pairTarget,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,State.writeReg,State.writeReg64,State.readReg,State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Crypto.ARM64.Imported.addWithCarry64_add]
  have grant : ∀ i : Fin 6, mid.mem.canWrite (pairTarget mid+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [ptr]
    exact w i
  rw [show zeroPairs 240 3 = [head] ++ List.replicate 3 zeroPair from rfl,
    decodedEvents_append,zero_prefix_trace mid 3 grant,ptr]
  rfl

private theorem init_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents initOne s = decodedEvents initOne t := by
  simp (config := {decide := true}) [initOne,decodedEvents,instructionObservation,dataAccesses,
    addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,
    State.writeReg,State.writeReg64,State.advancePC,pc,sp]

private theorem real_trace (p : Pointers l s) (pc : s.pc = base + 280#64)
    (rights : FillRights l s base) :
    decodedEvents realCode s = decodedEvents initOne s ++
      pairEventsSeries 3 (s.pc+12) l.work (constant base) (l.work+192#64) := by
  have shape : realCode = initOne ++ pairCode 3 := by decide +kernel
  let u := runDecoded initOne s
  have set := one_setup p pc
  have grant : WordGrants u.mem (u.readReg64 .x11) (u.readReg64 .x12) 6 := by
    change WordGrants (runDecoded initOne s).mem (pairSource (runDecoded initOne s))
      (pairTarget (runDecoded initOne s)) 6
    rw [set.memory,set.source,set.target]
    intro i h
    exact ⟨rights.source ⟨i,h⟩,rights.real ⟨i,h⟩⟩
  rw [shape,decodedEvents_append,series_events 3 u grant]
  change _ ++ pairEventsSeries 3 (runDecoded initOne s).pc (runDecoded initOne s).sp
    (pairSource (runDecoded initOne s)) (pairTarget (runDecoded initOne s)) = _
  rw [set.pc,set.stack,set.source,set.target,p.sp]

def fillEvents (s : State) := decodedEvents fillZ s

private theorem fill_trace (p : Pointers l s) (pc : s.pc = base + 280#64)
    (rights : FillRights l s base) :
    fillEvents s = (decodedEvents initOne s ++
      pairEventsSeries 3 (s.pc+12) l.work (constant base) (l.work+192#64)) ++
      ([⟨s.pc+36,s.pc+36+4#64,l.work,l.work,[]⟩] ++
        writeZeroEvents 3 (s.pc+36+4#64) l.work (l.work+240#64)) := by
  let t := runDecoded realCode s
  have re := real_effect p pc rights
  have work : t.readReg64 .x23 = l.work :=
    ((decoded_register_frame kept realCode s (by decide +kernel)).regs 23#5 (by decide)).trans p.work
  have writes : ∀ i : Fin 6, t.mem.canWrite (t.readReg64 .x23 + 240#64 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [work,re.memory,BlsFp12Conjugate.copyWords,writeWords_canWrite]
    exact rights.imag i
  rw [fillEvents,show fillZ = realCode ++ zeroPairs 240 3 from rfl,decodedEvents_append,
    real_trace p pc rights,zeros t writes,work,re.pc,re.stack,p.sp]

theorem fill_public (a : Pointers l s) (b : Pointers l t) (x : s.pc = base + 280#64)
    (y : t.pc = base + 280#64) (p : FillRights l s base) (q : FillRights l t base) :
    fillEvents s = fillEvents t := by
  rw [fill_trace a x p,fill_trace b y q,init_public (x.trans y.symm) (a.sp.trans b.sp.symm),x,y]

theorem fill_path (p : Pointers l s) (pc : s.pc = base + 280#64) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (rights : FillRights l s base) :
    Path true base s (fillEvents s) (afterOne s) ∧ RegisterFrame platform s (afterOne s) := by
  have effect := one_effect p pc rights
  have check := exact_fragments.2.2.1
  obtain ⟨_,r⟩ := fragment_replay (bytes := Image.arm64Instructions) (s := s) (base := base)
    check pc loaded (effect.2.2.2.trans live)
  have path := replay_main (k := true) (base := base) r (checkStraightLine_permitted check)
  rw [observed r] at path
  exact ⟨path,decoded_register_frame platform fillZ s (by decide +kernel)⟩

#print axioms fill_public
#print axioms fill_path

end Crypto.BlsMillerAdd.ARM64
