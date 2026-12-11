import Proofs.X25519MulStandard.RISCV64Serial
import Proofs.X25519MulStandard.RISCV64TraceCore

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants CodeGrants Replay execute loaded checkFragment fragment_replay dataGrants_append)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def allocate : Op := scalar (.addi 2 2 (-64)) 2

def loadPrefix : List Op :=
  [scalar (.load .double 13 10 0) 2, scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2, scalar (.load .double 16 10 24) 4,
   scalar (.load .double 17 11 0) 4, scalar (.load .double 28 11 24) 4]

def loadLeftRegister : Op := scalar (.load .double 10 11 8) 2

def loadRightRegister : Op := scalar (.load .double 11 11 16) 2

def clearRegisters : List Op := [clear 29, clear 30, clear 31]

def body : List Op := product ++ scale ++ sumLow ++ foldTop ++ foldLast ++ stores

def inputWindows : List Window := [⟨10,32,false⟩, ⟨11,32,false⟩]

def bodyWindows : List Window := [⟨2,64,false⟩, ⟨2,64,true⟩, ⟨12,32,true⟩]

structure Grants (s : CPU) : Prop where
  left : Window.permitted ⟨10,32,false⟩ s
  right : Window.permitted ⟨11,32,false⟩ s
  scratchAlign : (stackBase s).toNat % 8 = 0
  scratchRead : s.mem.canRead (stackBase s) 64 = true
  scratchWrite : s.mem.canWrite (stackBase s) 64 = true
  output : Window.permitted ⟨12,32,true⟩ s

private theorem entry_parts : entry = [allocate] ++ loadPrefix ++ [loadLeftRegister] ++
    [loadRightRegister] ++ clearRegisters := by rfl

private theorem program_parts : program = entry ++ body ++ exit := by
  simp only [program, body, List.append_assoc]

private theorem loadPrefix_preserves (s : CPU) :
    let t := execute loadPrefix s
    t.reg 11 = s.reg 11 ∧ t.mem = s.mem := by
  refine ⟨?_,rfl⟩
  simp (config := {decide := true}) [loadPrefix, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private theorem allocation_grants (s : CPU) (g : Grants s) :
    ∀ w ∈ inputWindows, w.permitted (execute [allocate] s) := by
  intro w hit
  simp only [inputWindows, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact grant_after (windows := [⟨10,32,false⟩]) (op := allocate) (by decide)
      (fun w hit => (List.mem_singleton.mp hit).symm ▸ g.left) _ List.mem_cons_self
  · exact grant_after (windows := [⟨11,32,false⟩]) (op := allocate) (by decide)
      (fun w hit => (List.mem_singleton.mp hit).symm ▸ g.right) _ List.mem_cons_self

set_option maxHeartbeats 1800000 in
private theorem entry_grants (s : CPU) (g : Grants s) : DataGrants entry s := by
  let a := execute [allocate] s
  let p := execute loadPrefix a
  let q := execute [loadLeftRegister] p
  have first : DataGrants [allocate] s := ⟨rfl,trivial⟩
  have preloads : DataGrants loadPrefix a := grants_of_windows a loadPrefix inputWindows (by decide +kernel)
    (allocation_grants s g)
  have continued : Window.permitted ⟨11,32,false⟩ p := by
    have keep := loadPrefix_preserves a
    have ap : a.reg 11#5 = s.reg 11#5 := by
      simp (config := {decide := true}) [a, allocate, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    have same : p.reg 11 = s.reg 11 := keep.1.trans ap
    have mem : p.mem = s.mem := keep.2.trans (show a.mem = s.mem from rfl)
    change (p.reg 11).toNat % 8 = 0 ∧ p.mem.canRead (p.reg 11) 32 = true
    rw [same, mem]
    exact g.right
  have leftCopy : DataGrants [loadLeftRegister] p := grants_of_windows p _ [⟨11,32,false⟩] (by decide)
    (fun w hit => (List.mem_singleton.mp hit).symm ▸ continued)
  have lastRead : Window.permitted ⟨11,32,false⟩ q :=
    grant_after (windows := [⟨11,32,false⟩]) (op := loadLeftRegister) (by decide)
      (fun w hit => (List.mem_singleton.mp hit).symm ▸ continued) _ List.mem_cons_self
  have rightCopy : DataGrants [loadRightRegister] q :=
    ⟨data_granted q _ [⟨11,32,false⟩] (by decide)
      (fun w hit => (List.mem_singleton.mp hit).symm ▸ lastRead), trivial⟩
  have noData : DataGrants clearRegisters (execute [loadRightRegister] q) :=
    grants_of_windows _ _ [] (by decide) (by simp)
  rw [entry_parts]
  simp only [List.append_assoc, dataGrants_append, execute_append]
  exact ⟨first, preloads, leftCopy, rightCopy, noData⟩

set_option maxRecDepth 16384 in
theorem program_grants (s : CPU) (g : Grants s) : DataGrants program s := by
  rw [program_parts]
  simp only [List.append_assoc, dataGrants_append, execute_append]
  refine ⟨entry_grants s g, ?_, grants_of_windows _ _ [] (by decide) (by simp)⟩
  let a := execute entry s
  have facts : EntryResult s a := entry_effect s
  apply grants_of_windows a body bodyWindows (by decide +kernel)
  intro w hit
  simp only [bodyWindows, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · change (a.reg 2).toNat % 8 = 0 ∧ a.mem.canRead (a.reg 2) 64 = true
    rw [facts.stack, facts.memory]
    exact ⟨g.scratchAlign,g.scratchRead⟩
  · change (a.reg 2).toNat % 8 = 0 ∧ a.mem.canWrite (a.reg 2) 64 = true
    rw [facts.stack, facts.memory]
    exact ⟨g.scratchAlign,g.scratchWrite⟩
  · change (a.reg 12).toNat % 8 = 0 ∧ a.mem.canWrite (a.reg 12) 32 = true
    rw [facts.target, facts.memory]
    exact g.output

set_option maxRecDepth 32768 in
theorem path_checked : checkFragment instructions 0 program = true := by decide +kernel

theorem native_trace {base : Addr} (s : CPU) (pc : s.pc = base)
    (code : loaded instructions base s) (codeRights : CodeGrants instructions base s)
    (rights : Grants s) :
    ∃ trace, Replay instructions base s program trace (execute program s) :=
  fragment_replay path_checked (by simpa using pc) code codeRights (program_grants s rights)

end Crypto.X25519.Mul.Standard.RISCV64
