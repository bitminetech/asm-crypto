import Proofs.BlsKeyCacheFill.ARMPath
import Proofs.BlsKeyCacheFill.ARMRestore

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def captured (s : State) := runDecoded capture s
def counted (s : State) := runDecoded compareCount (captured s)
def carry (s : State) := total (loaded s) < (loaded s).readReg64 .x20
def within (s : State) := total (loaded s) ≤ (loaded s).readReg64 .x9
instance (s : State) : Decidable (carry s) := by unfold carry;infer_instance
instance (s : State) : Decidable (within s) := by unfold within;infer_instance

def beginTrace (s : State) :=
  decodedEvents capture s ++ if carry s then decodedEvents clipEnd (captured s) else
    decodedEvents compareCount (captured s) ++ if within s then [] else decodedEvents clipEnd (counted s)

theorem start_branches (s : State) : started s =
    if carry s then runDecoded clipEnd (captured s)
    else if within s then counted s else runDecoded clipEnd (counted s) := by
  have cap : captured s = runDecoded sumGate (loaded s) := by
    rw [captured,capture_bytes,run_append,run_append];rfl
  simp only [started,boundsCode,run_append,counted,cap,carry,within]
  split
  · rfl
  · split <;> simp [run_append,runDecoded,List.foldl_append]

theorem capture_result (s : State) (init : Initialized s (reserved s)) (input : Loaded (reserved s) (loaded s)) :
    (captured s).pc = s.pc + (if carry s then 68#64 else 60#64) ∧
    (captured s).status = s.status ∧
    ((captured s).readReg64 .x21 ≤ (captured s).readReg64 .x9 ↔ within s) := by
  have cap : captured s = runDecoded sumGate (loaded s) := by
    rw [captured,capture_bytes,run_append,run_append];rfl
  rw [cap,sum_effect]
  refine ⟨?_,input.live.trans init.live,?_⟩
  · simp only [State.setPC,input.pc,init.pc,carry]
    split <;> simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [State.setPC,State.setPState,added,State.writeReg64,
      State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,within]

theorem compare_result (s : State) (init : Initialized s (reserved s)) (input : Loaded (reserved s) (loaded s))
    (no : ¬carry s) :
    (counted s).pc = s.pc + (if within s then 72#64 else 68#64) ∧ (counted s).status = s.status := by
  obtain ⟨p,h,le⟩ := capture_result s init input
  rw [counted,compare_effect]
  refine ⟨?_,h⟩
  simp only [State.setPC,p,if_neg no,le]
  split <;> simp [BitVec.add_assoc]

theorem clip_path (s : State) (base : Word) (site : s.pc = base+68#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents clipEnd s) (runDecoded clipEnd s) := by
  apply segment fragments.2.2.1 site code
  rw [clip_effect];exact live

theorem start_path (s : State) (code : (wrapper s.pc).CodeLoaded s.mem) (live : s.status = .Running)
    (init : Initialized s (reserved s)) (input : Loaded (reserved s) (loaded s)) :
    LinkedExecution (imageAt s.pc) s (beginTrace s) (started s) := by
  obtain ⟨p,h,_⟩ := capture_result s init input
  have first : LinkedExecution (imageAt s.pc) s (decodedEvents capture s) (captured s) :=
    segment fragments.1 (by simp) code (h.trans live)
  rw [beginTrace,start_branches]
  by_cases over : carry s
  · rw [if_pos over,if_pos over]
    rw [if_pos over] at p
    exact first.append (clip_path _ _ p (first.keeps_code code) (h.trans live))
  rw [if_neg over,if_neg over]
  rw [if_neg over] at p
  obtain ⟨q,k⟩ := compare_result s init input over
  have middle : LinkedExecution (imageAt s.pc) (captured s) (decodedEvents compareCount (captured s)) (counted s) :=
    segment fragments.2.1 p (first.keeps_code code) (k.trans live)
  by_cases fit : within s
  · rw [if_pos fit,if_pos fit,List.append_nil]
    exact first.append middle
  · rw [if_neg fit,if_neg fit]
    rw [if_neg fit] at q
    exact first.append (middle.append (clip_path _ _ q (middle.keeps_code (first.keeps_code code)) (k.trans live)))

end Crypto.BlsKeyCacheFill.ARM64
