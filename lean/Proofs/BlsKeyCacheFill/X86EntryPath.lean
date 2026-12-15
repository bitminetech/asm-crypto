import Proofs.BlsKeyCacheFill.X86Prologue

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_append)
open Crypto.X86_64 (byteView)

variable {s : Cpu} {a : Authority} {base : Val}

open Crypto.Poly1305.X86_64 (move_effect)

def captured (s : Cpu) := execute capture s
def counted (s : Cpu) := execute compareCount (captured s)
def carry (s : Cpu) := total (reserved s) < (reserved s).regs.get .r13
def within (s : Cpu) := total (reserved s) ≤ (reserved s).regs.get .rax
instance (s : Cpu) : Decidable (carry s) := by unfold carry;infer_instance
instance (s : Cpu) : Decidable (within s) := by unfold within;infer_instance

def beginTrace (s : Cpu) :=
  parentTrace capture s ++ if carry s then parentTrace clipEnd (captured s) else
    parentTrace compareCount (captured s) ++ if within s then [] else parentTrace clipEnd (counted s)

theorem start_branches (s : Cpu) : started s =
    if carry s then execute clipEnd (captured s)
    else if within s then counted s else execute clipEnd (counted s) := by
  have cap : captured s = execute sumGate (reserved s) := by rw [captured,capture_bytes,execute_append];rfl
  simp only [started,boundsCode,execute_append,counted,cap,carry,within]
  split
  · rfl
  · split <;> simp [execute_append,execute,List.foldl_append]

theorem add_pc (s : Cpu) (live : s.ms = none) (clip : canonical (s.rip+10#64) = true) :
    execute sumGate s = {(summed s) with rip := s.rip + if total s < s.regs.get .r13 then 10#64 else 5#64} := by
  rw [bounds_bytes.1]
  simp only [execute,List.foldl_cons,List.foldl_nil,add_effect _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 5#64) = true
    simpa only [BitVec.add_assoc] using clip)]
  simp only [summed,carry_add,decide_eq_true_eq,total,BitVec.add_assoc]
  split <;> rfl
theorem capture_result (s : Cpu) (live : s.ms = none) (clip : canonical (s.rip+44#64) = true) :
    (captured s).rip = s.rip + (if carry s then 44#64 else 39#64) ∧
    (captured s).ms = none ∧
    ((captured s).regs.get .r13 ≤ (captured s).regs.get .rax ↔ within s) := by
  have cap : captured s = execute sumGate (reserved s) := by rw [captured,capture_bytes,execute_append];rfl
  have k : Initialized s (reserved s) := initial_effect s live
  rw [cap,add_pc _ k.live (by rw [k.pc,BitVec.add_assoc];exact clip)]
  refine ⟨?_,k.live,?_⟩
  · simp only [k.pc,carry];split <;> simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [summed,Regs.get_set_same,Regs.get_set_ne,within]

theorem compare_result (s : Cpu) (live : s.ms = none) (loop : canonical (s.rip+8#64) = true) :
    let t := execute compareCount s
    t.ms = none ∧ t.rip = s.rip + (if s.regs.get .r13 ≤ s.regs.get .rax then 8#64 else 5#64) := by
  simp only [bounds_bytes.2.1,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp_effect _ _ _ live,step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 3#64) = true
    simpa only [BitVec.add_assoc] using loop)]
  simp only [lower_same,decide_eq_true_eq,BitVec.add_assoc,live]
  split <;> exact ⟨trivial,rfl⟩

theorem clip_path (s : Cpu) (site : s.rip = base+44#64)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a) (live : s.ms = none) :
    LinkedReplay (mainFamily base) a s (parentTrace clipEnd s) (execute clipEnd s) := by
  refine fragment_replay fragments.2.2.1 site code rights ?_ ?_
  · rw [bounds_bytes.2.2.1];exact ⟨⟨[],rfl,by simp⟩,trivial⟩
  · simp only [bounds_bytes.2.2.1,execute,List.foldl_cons,List.foldl_nil,move_effect _ _ _ live,live]

theorem start_path (s : Cpu) (site : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (grant : DataGrants a capture s) (clip : canonical (base+44#64) = true)
    (loop : canonical (base+47#64) = true) :
    LinkedReplay (mainFamily base) a s (beginTrace s) (started s) := by
  obtain ⟨p,h,le⟩ := capture_result s live (by rw [site];exact clip)
  have first : LinkedReplay (mainFamily base) a s (parentTrace capture s) (captured s) :=
    fragment_replay fragments.1 (by simpa using site) code rights grant h
  have after := first.keeps_code ⟨rights.code,rights.separate⟩ code
  rw [beginTrace,start_branches]
  by_cases wrap : carry s
  · rw [if_pos wrap,if_pos wrap]
    rw [if_pos wrap,site] at p
    exact first.append (clip_path _ p after rights h)
  rw [if_neg wrap,if_neg wrap]
  rw [if_neg wrap,site] at p
  obtain ⟨k,q⟩ := compare_result (captured s) h (by rw [p,BitVec.add_assoc];exact loop)
  have middle : LinkedReplay (mainFamily base) a (captured s) (parentTrace compareCount (captured s)) (counted s) :=
    fragment_replay fragments.2.1 p after rights
      (by rw [bounds_bytes.2.1];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) k
  by_cases fit : within s
  · rw [if_pos fit,if_pos fit,List.append_nil];exact first.append middle
  · rw [if_neg fit,if_neg fit]
    rw [if_neg (mt le.mp fit),p,BitVec.add_assoc] at q
    exact first.append (middle.append (clip_path _ q
      (middle.keeps_code ⟨rights.code,rights.separate⟩ after) rights k))

end Crypto.BlsKeyCacheFill.X86_64
