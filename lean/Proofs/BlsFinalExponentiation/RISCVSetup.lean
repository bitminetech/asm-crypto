import Proofs.BlsFinalExponentiation.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded)
open Crypto.Poly1305.RISCV64 (scalar savedBase)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFp2Add.RISCV64 (no_windows)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Mul (isCanonical element coefficient_valid coefficient_inside coefficientAt fp6_bytes_agree)

variable {base : Addr} {s t : CPU} {c : Invocation base}

theorem short_effect (s : CPU) :
    let t := runDecoded short s
    t.pc = s.pc + 268#64 ∧ t.reg 10#5 = 1#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ Platform s t ∧ t.mem = s.mem := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | (change Platform _ _; rintro r (rfl|rfl)) | skip
  all_goals simp (config := {decide := true}) [show short = [.core (scalar (.addi 10 0 1) 2),.core (scalar (.jump 266) 2)] by rfl,runDecoded,scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem setup_effect (s : CPU) :
    let t := runDecoded setupArgs s
    t.pc = s.pc + 16#64 ∧ t.reg 9#5 = s.reg 12#5 ∧ t.reg 18#5 = s.reg 10#5 ∧
    t.reg 19#5 = s.reg 11#5 + 8#64 ∧ t.reg 20#5 = s.pc + 22210#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧ Platform s t ∧ t.mem = s.mem := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (change Platform _ _; rintro r (rfl|rfl)) | skip
  all_goals simp (config := {decide := true}) [show setupArgs = [scalar (.add 9 0 12) 2, scalar (.add 18 0 10) 2, scalar (.addi 19 11 8) 4,
     scalar (.auipc 20 0x5000) 4, scalar (.addi 20 20 0x6ba) 4].map Op.core by rfl,runDecoded,scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem Guard.placed (g : Guard c s) : Placed c.start s.mem := by rw [g.mem]; exact c.savedPlaced

theorem short_path (g : Guard c s) (small : c.size < needed) :
    AtRestore c (runDecoded short s) (guardTrace c.cpu ++ trace short s) := by
  have pc : s.pc = c.start.pc + 42#64 := by rw [g.pc,decision,if_neg (Nat.not_le_of_lt small)]
  have run := g.placed.part (a := c.ambient) fragments.2.1 pc (no_windows wrapper_windows.2.2.2.2.1)
  obtain ⟨next,ret,stack,platform,m⟩ := short_effect s
  have mem := m.trans g.mem
  refine ⟨g.path.append run,?_,stack.trans g.stack,
    fun r hr => (platform r hr).trans (g.platform r hr),fun p _ => congrArg (fun n => Arm64.Memory.cells n p) mem,
    ⟨?_,fun h => False.elim (Nat.not_le_of_lt small h),?_⟩,?_⟩
  · rw [next,pc,BitVec.add_assoc]; rfl
  · change _ = status c.size
    rw [ret,status,if_neg (Nat.not_le_of_lt small)]
  · intro _ p hit
    rw [mem]
    apply c.outside
    intro holds
    have stk := c.save_inside p holds
    exact hit.elim (fun h => c.entry.stackOutput p ⟨stk,h⟩) (fun h => c.entry.stackWork p ⟨stk,h⟩)
  · intro p away
    rw [mem]
    exact c.outside p (fun h => away (.inl (c.save_inside p h)))

theorem setup_resources (c : Invocation base) (fit : needed ≤ c.size) {events : List (List Observation)}
    (path : Path c.start c.ambient c.cpu events t) (memory : t.mem = (saved c.cpu).mem) :
    Resources c.start c.ambient c.layout t := by
  have r := c.resources fit
  refine ⟨by rw [memory]; exact c.savedPlaced,r.valid,r.table,r.slots,r.stack,r.data.keep ?_,
    fun p hit => ⟨path.read p (r.tables p hit).1,(r.tables p hit).2⟩,
    fun i p hit => path.read p (r.inputs i p hit),fun p hit => path.read p (r.area p hit),?_,
    r.cover,r.permissions.preserved path.permissions⟩
  · intro p hit
    rw [memory]
    exact c.outside p (fun h => (c.entry.separated p (.inl (c.save_inside p h))).1 hit)
  · intro p w
    exact ⟨(allPerm_eq_of_perm path.permissions (fun p => p.w && !p.x) p 1).trans (r.write p w).1,
      (r.write p w).2⟩

theorem setup_input (c : Invocation base) (m : Arm64.Memory) (memory : m = (saved c.cpu).mem) :
    isCanonical m c.layout.input ∧ element m c.layout.input = element c.cpu.mem (c.cpu.reg 10#5) := by
  have eq (i : Fin 2) := fp6_bytes_agree m c.cpu.mem (coefficient_valid c.entry.valid.source i)
    (fun p hit => by
      rw [memory]
      exact c.outside p (fun stk => c.entry.stackInput p ⟨c.save_inside p stk,coefficient_inside c.entry.valid.source i p hit⟩))
  have ptr : c.layout.input = (buffers c.cpu c.size).src := rfl
  rw [ptr]
  constructor
  · intro i
    rw [eq i]
    exact c.entry.canonical i
  · unfold element
    have low := eq 0
    have high := eq 1
    simp [coefficientAt] at low high
    rw [low,high]
    rfl

structure Captured (c : Invocation base) (t : CPU) : Prop where
  path : Path c.start c.ambient c.cpu (guardTrace c.cpu ++ trace setupArgs (checkedState c.cpu)) t
  cursor : Cursor c.start c.ambient (savedBase c.cpu) c.layout 62 t
  canonical : isCanonical t.mem c.layout.input
  input : element t.mem c.layout.input = element c.cpu.mem (c.cpu.reg 10#5)
  memory : t.mem = (saved c.cpu).mem
  platform : Platform c.cpu t

theorem capture_run (c : Invocation base) (fit : needed ≤ c.size) :
    Captured c (runDecoded setupArgs (checkedState c.cpu)) := by
  have g := guard_run c
  have pc : (checkedState c.cpu).pc = c.start.pc + 46#64 := by rw [g.pc,decision,if_pos fit]
  have run := g.placed.part (a := c.ambient) fragments.2.2.1 pc (no_windows wrapper_windows.2.2.2.2.2.1)
  obtain ⟨next,dst,src,work,tab,sp,platform,m⟩ := setup_effect (checkedState c.cpu)
  have path := g.path.append run
  have mem := m.trans g.mem
  obtain ⟨ok,value⟩ := setup_input c _ mem
  refine ⟨path,⟨?_,sp.trans g.stack,stack_align (n := 112) c.entry.stackAligned (by decide),
    c.room,rfl,Crypto.HMACSHA256.stackRegion_valid _ _ c.room,
    ⟨dst.trans g.dst,src.trans g.src,?_,?_⟩,setup_resources c fit path mem,fun h => False.elim ((by decide : (62 : Nat) ≠ 310) h)⟩,
    ok,value,mem,fun r hr => (platform r hr).trans (g.platform r hr)⟩
  · rw [next,pc,BitVec.add_assoc]; rfl
  · rw [work,g.work]; rfl
  · rw [tab,pc,BitVec.add_assoc]; rfl

end Crypto.BlsFinalExponentiation.RISCV64
