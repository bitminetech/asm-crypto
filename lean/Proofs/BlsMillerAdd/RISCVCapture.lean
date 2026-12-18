import Proofs.BlsMillerAdd.RISCVSites
import Proofs.Poly1305.RISCV64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMiller (Layout)

open Crypto.BlsMillerAdd.Image
open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance reg_write pc_put pc_advance
  memory_put memory_advance memory_write)
open Crypto.Poly1305.RISCV64 (execute execute_append scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def locations (s : CPU) : Layout :=
  ⟨true, s.reg 10, s.reg 11, s.reg 12, s.reg 13, s.reg 2 - 720#64,
    ⟨s.reg 2 - 2784#64, 2064⟩⟩

def saved : Nat → Reg
  | 0 => 1
  | 1 => 9
  | i => BitVec.ofNat 5 (i + 16)

def enter : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.addi 2 2 (-720#64)) 4,
   scalar (.store .double 1 2 672) 4,
   scalar (.store .double 9 2 680) 4,
   scalar (.store .double 18 2 688) 4,
   scalar (.store .double 19 2 696) 4,
   scalar (.store .double 20 2 704) 4,
   scalar (.store .double 21 2 712) 4]

def capture : List Crypto.Poly1305.RISCV64.Op := enter ++
  [scalar (.add 18 0 10) 2, scalar (.add 19 0 11) 2, scalar (.add 20 0 12) 2, scalar (.add 9 0 13) 2, scalar (.add 21 0 2) 2]

theorem capture_code : checkFragment riscvInstructions 0 (capture.map .core) = true := by decide +kernel

private theorem store_effect (s : CPU) (r : Reg) (off : Addr) :
    (scalar (.store .double r 2 off) 4).step s =
      (s.advance 4).write (s.mem.write64 (s.reg 2 + off) (s.reg r)) := rfl

private theorem add_effect (s : CPU) (d r : Reg) :
    (scalar (.add d 0 r) 2).step s = (s.advance 2).put d (s.reg 0 + s.reg r) := rfl

private theorem alloc_effect (s : CPU) (off : Addr) :
    (scalar (.addi 2 2 off) 4).step s = (s.advance 4).put 2 (s.reg 2 + off) := rfl

structure Pointers (l : Layout) (s : CPU) : Prop where
  point : s.reg 18 = l.t
  affine : s.reg 19 = l.q
  scalar : s.reg 20 = l.p
  line : s.reg 9 = l.line
  work : s.reg 21 = l.work
  sp : s.reg 2 = l.work

structure Captured (s t : CPU) : Prop where
  pointers : Pointers (locations s) t
  memory : t.mem = writeWords s.mem (s.reg 2 - 48#64) (fun i => s.reg (saved i)) 6
  pc : t.pc = s.pc + 38#64

private structure SavedPrefix (s : CPU) (i : Nat) (t : CPU) : Prop where
  regs : ∀ r, t.reg r = (s.put 2 (s.reg 2 - 720#64)).reg r
  mem : t.mem = writeWords s.mem (s.reg 2 - 48#64) (fun j => s.reg (saved j)) i
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 + 4 * i)

private theorem SavedPrefix.push {s t : CPU} {i : Nat} (h : SavedPrefix s i t) (off : Addr)
    (fits : -720#64 + off = -48#64 + BitVec.ofNat 64 (8 * i) ∧ saved i ≠ 2#5 ∧ saved i ≠ 0#5) :
    SavedPrefix s (i + 1) ((scalar (.store .double (saved i) 2 off) 4).step t) := by
  have addr : t.reg 2 + off = s.reg 2 - 48#64 + BitVec.ofNat 64 (8 * i) := by
    rw [h.regs]
    simp [reg_put, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact fits.1
  have src : t.reg (saved i) = s.reg (saved i) := by
    rw [h.regs]
    rw [reg_put]
    split
    · rename_i impossible
      exact (fits.2.2 impossible).elim
    split
    · rename_i impossible
      exact (fits.2.1 impossible).elim
    rfl
  rw [store_effect]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [reg_write, reg_advance, h.regs]
  · rw [memory_write, h.mem, addr, src]
    rfl
  · change t.pc + 4#64 = _
    rw [h.pc, BitVec.add_assoc]
    simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem enter_saved (s : CPU) : SavedPrefix s 6 (execute enter s) := by
  have h0 : SavedPrefix s 0 ((scalar (.addi 2 2 (-720#64)) 4).step s) := by
    rw [alloc_effect]
    refine ⟨?_, rfl, rfl⟩
    intro r
    rw [← BitVec.sub_eq_add_neg]
    simp only [reg_put, reg_advance]
  have h1 := h0.push 672#64 (by decide)
  have h2 := h1.push 680#64 (by decide)
  have h3 := h2.push 688#64 (by decide)
  have h4 := h3.push 696#64 (by decide)
  have h5 := h4.push 704#64 (by decide)
  have h6 := h5.push 712#64 (by decide)
  exact h6

theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs, mem, pc⟩ := enter_saved s
  rw [capture, execute_append]
  generalize save : execute enter s = t
  rw [save] at regs mem pc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [execute, List.foldl_cons, List.foldl_nil, add_effect] <;>
    simp [locations, reg_put, reg_advance, pc_put, pc_advance, mem, pc, regs, BitVec.add_assoc]

#print axioms capture_code
#print axioms capture_effect

end Crypto.BlsMillerAdd.RISCV64
