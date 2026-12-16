import Proofs.BlsG2InSubgroup.ARMStore
import Proofs.HMACSHA256.ARM64Return
import Proofs.BlsG1Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register frameMem writeWords_word
  read64_eq_of_cells savedRegister decodedEvents)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read InstructionObservation)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)

variable {base : Word} {c : Invocation base} {s : State}

structure ExitReady (c : Invocation base) (s : State) : Prop where
  stable : Stable c s
  pc : s.pc = base+216#64
  stack : s.sp = c.cpu.sp-96#64
  live : s.status = .Running
  ok : s.readReg64 .x0 = 0#64
  frameMemEq : ∀ p, (frame c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

theorem ExitReady.saved (a : ExitReady c s) (i : Fin 12) :
    s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
  rw [a.stack]
  have same : s.mem.read64 ((frame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((frame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply a.frameMemEq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.frame_valid _ (by change 8 * i.val + j.val < 96; omega)
  exact same.trans (writeWords_word _ _ _ 12 _ i.isLt (by decide))

theorem ExitReady.readable (a : ExitReady c s) (i : Fin 12) :
    s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [a.stack]
  exact a.stable.readable _ _ (caller_region_read _ _ c.frame_valid
    (fun p hit => c.readStack p (c.frame_inside p hit)) _ _ (by change 8 * i.val + 8 ≤ 96; omega))

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsG1Add.ARM64 (word_store_same word_store_outside)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
def output := collect ++ storeFlag
def leave := restoreCode 96#64

theorem ending : checkStraightLine program 96 output = true ∧
    checkStraightLine program 216 leave = true := by decide +kernel

def finalState (s : State) := runDecoded leave s
theorem ExitReady.aligned (a : ExitReady c s) : s.spAligned = true := by
  change ((s.sp &&& 15#64) == 0#64) = true
  rw [a.stack,c.frame_aligned];rfl

theorem ExitReady.effect (a : ExitReady c s) : finalState s = restoreState s 96#64 :=
  return_code s 96#64 a.aligned a.readable

theorem ExitReady.events (a : ExitReady c s) :
    decodedEvents leave s = frameReturnEvents (base+216#64) (c.cpu.sp-96#64) 96#64 (c.cpu.readReg64 .lr) := by
  have lr : s.mem.read64 (s.sp+8#64) = c.cpu.readReg64 .lr := a.saved 1
  rw [leave,restore_code_events s _ a.aligned a.readable,lr,a.pc,a.stack]

structure Restored (c : Invocation base) (s t : State) : Prop where
  path : LinkedExecution base s (decodedEvents leave s) t
  caller : ReturnFacts c.cpu t
  memory : t.mem = s.mem
  status : t.readReg64 .x0 = 0#64

theorem ExitReady.restore (a : ExitReady c s) : Restored c s (finalState s) := by
  have live : (finalState s).status = .Running := by rw [a.effect]; exact a.live
  refine ⟨fragment ending.2 a.pc (a.stable.code .wrapper) live,⟨?_,?_,live,?_⟩,?_,?_⟩
  · rw [a.effect]; exact a.saved 1
  · rw [a.effect]; change s.sp+96#64 = c.cpu.sp; rw [a.stack,BitVec.sub_add_cancel]
  · intro i; rw [a.effect,restored_register]; exact a.saved i
  · rw [a.effect]; rfl
  · rw [a.effect]; exact a.ok

variable {e : Trace}
def flagEvents (base : Word) (s : State) : Trace :=
  scanEvents (base+96#64) (s.sp-960#64) (s.sp-960#64) 12 ++
    publishEvents (base+196#64) (s.sp-960#64) (s.readReg64 .x1)

theorem Cursor.dst (a : Cursor c 3 s e) : s.readReg64 .x19 = c.cpu.sp-960#64 :=
  congrFun a.bankEq .result

theorem Cursor.available (a : Cursor c 3 s e) :
    ∀ i < 12, s.mem.canRead (s.readReg64 .x19 + offset i) 8 = true := by
  intro i hi
  rw [a.dst]
  exact (stable a.path a.outside).readable _ _ (caller_region_read _ _ (c.layout.valid .result)
    (c.reads .result) (192 + 8 * i) 8 (by change _ ≤ 288;omega))

theorem Cursor.flagWrite (a : Cursor c 3 s e) :
    s.mem.canWrite (s.readReg64 .x22) 8 = true := by
  rw [a.flag]
  have h := caller_region_write _ _ c.flagValid
    (fun p hp => (stable a.path a.outside).writable p (.inr hp)) 0 8 (by change 0+8 ≤ 8;decide)
  simpa only [flagRegion,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h

theorem Cursor.publish (a : Cursor c 3 s e) :
    Published s (runDecoded output s) (bit (test (inputPoint c.cpu))) (base+216#64) ∧
    decodedEvents output s = flagEvents base c.cpu := by
  obtain ⟨b,tr⟩ := scan_effect s 12 a.available
  obtain ⟨w,ev⟩ := store_effect (runDecoded (scan 12) s) (by rw [b.mem,b.flag];exact a.flagWrite)
  have pc : s.pc = base+96#64 := a.pc
  have endpc : position s.pc 12 = base+196#64 := by
    simp [position,pc,BitVec.add_assoc]
  have st : s.sp = c.cpu.sp-960#64 := a.stack
  rw [show output = scan 12 ++ storeFlag from rfl,run_append,decodedEvents_append,
    tr,ev,b.pcEq,b.sp,b.flag,endpc,a.flag,pc,st,a.dst]
  refine ⟨⟨by rw [w.pcEq,b.pcEq,endpc,BitVec.add_assoc];rfl,by rw [w.sp,b.sp],
    ?_,w.live.trans b.live,w.ok⟩,rfl⟩
  rw [w.mem,b.mem,b.flag,b.value,accum_eq,a.dst]
  have value := aggregate_zero a.values.final
  change (aggregate s.mem (c.cpu.sp-960#64) == 0#64) = _ at value
  rw [value]
  rfl

structure Emitted (c : Invocation base) (s t : State) : Prop where
  path : LinkedExecution base s (flagEvents base c.cpu) t
  exit : ExitReady c t
  value : t.mem.read64 (c.cpu.readReg64 .x1) = bit (test (inputPoint c.cpu))

theorem emitted (a : Cursor c 3 s e) {u : State}
    (run : LinkedExecution base s (flagEvents base c.cpu) u)
    (w : Published s u (bit (test (inputPoint c.cpu))) (base+216#64)) : Emitted c s u := by
  have mem := w.mem
  rw [a.flag] at mem
  refine ⟨run,⟨stable (a.path.append run) ?_,w.pcEq,?_,w.live.trans a.live,w.ok,?_⟩,?_⟩
  · intro p hp
    rw [mem,word_store_outside _ _ _ c.flagValid (fun hit => hp (.inr hit))]
    exact a.outside p hp
  · have st : s.sp = c.cpu.sp-960#64 := a.stack
    rw [w.sp,st];bv_omega
  · intro p hp
    rw [mem,word_store_outside _ _ _ c.flagValid (fun hit => c.flagApart p ⟨c.frame_inside p hp,hit⟩)]
    exact a.frameEq p hp
  · rw [mem,word_store_same]

theorem Cursor.emit (a : Cursor c 3 s e) : Emitted c s (runDecoded output s) := by
  have h := a.publish
  have p : s.pc = base+96#64 := a.pc
  have path := fragment ending.1 p (a.path.keeps_code (c.code .wrapper)) (h.1.live.trans a.live)
  rw [h.2] at path
  exact emitted a path h.1

#print axioms Cursor.emit
end Crypto.BlsG2InSubgroup.ARM64
