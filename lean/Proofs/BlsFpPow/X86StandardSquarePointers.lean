import Proofs.BlsFpPow.X86StandardActiveProduct
import Proofs.BlsFpPow.X86ADXActiveProduct

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect move move_effect)

abbrev SquareSite := Fin 4
def squareSite (j : SquareSite) : Site := ⟨j.val + 1, by have := j.isLt; omega⟩
def squareOffset (j : SquareSite) : Nat := 430 + 17 * j.val
def squareSource (j : SquareSite) : Slot := if j.val % 2 = 0 then 0 else 1
def squareDest (j : SquareSite) : Slot := if j.val % 2 = 0 then 1 else 0

def squareArgs (j : SquareSite) : List Instr :=
  if j.val % 2 = 0 then
    [leaWord .rdi .rsp 0#64 4, move .rsi .rdi, leaWord .rdx .rsp 48#64 5]
  else
    [leaWord .rdi .rsp 48#64 5, move .rsi .rdi, leaWord .rdx .rsp 0#64 4]

set_option maxRecDepth 17000 in
theorem square_addresses (accelerated : Bool) (j : SquareSite) :
    checkedFragment accelerated (squareOffset j) (squareArgs j) = true ∧
    squareOffset j + 12 = siteOffset (squareSite j) ∧ siteOffset (squareSite j) + 5 = squareOffset j + 17 := by
  cases accelerated <;> fin_cases j <;> decide +kernel

structure SquarePrepared (s t : Cpu) (src dst : Val) : Prop where
  output : t.regs.get .rdx = dst
  left : t.regs.get .rdi = src
  right : t.regs.get .rsi = src
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 12#64
  memory : t.mem = s.mem
  live : t.ms = s.ms

private theorem prepare_offsets (s : Cpu) (src dst : Val) (a b : Nat)
    (live : s.ms = none) :
    let code := [leaWord .rdi .rsp src a, move .rsi .rdi, leaWord .rdx .rsp dst b]
    (execute code s).regs.get .rdi = s.regs.get .rsp + src ∧
    (execute code s).regs.get .rsi = s.regs.get .rsp + src ∧
    (execute code s).regs.get .rdx = s.regs.get .rsp + dst ∧
    (execute code s).regs.get .rsp = s.regs.get .rsp ∧
    (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → (execute code s).regs.get r = s.regs.get r) ∧
    (execute code s).rip = s.rip + BitVec.ofNat 64 (a + 3 + b) ∧
    (execute code s).mem = s.mem ∧ (execute code s).ms = s.ms := by
  let first := step (leaWord .rdi .rsp src a) s
  let second := step (move .rsi .rdi) first
  have p := lea_word_effect s .rdi .rsp src a live
  have pLive : first.ms = none := (congrArg Cpu.ms p).trans live
  have q := move_effect first .rsi .rdi pLive
  have qLive : second.ms = none := (congrArg Cpu.ms q).trans pLive
  have r := lea_word_effect second .rdx .rsp dst b qLive
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [r, show second = _ from q, show first = _ from p]
  simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp), Regs.get_set_same]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, trivial, trivial⟩
  · intro reg rdi rsi rdx
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm rdx), Regs.get_set_ne _ _ _ _ (Ne.symm rsi),
      Regs.get_set_ne _ _ _ _ (Ne.symm rdi)]
  · simp [BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxRecDepth 12000 in
theorem prepare_square (s : Cpu) (j : SquareSite) (live : s.ms = none) :
    SquarePrepared s (execute (squareArgs j) s)
      (s.regs.get .rsp + BitVec.ofNat 64 (48 * (squareSource j).val))
      (s.regs.get .rsp + BitVec.ofNat 64 (48 * (squareDest j).val)) := by
  by_cases even : j.val % 2 = 0
  · obtain ⟨l, r, d, sp, saved, pc, mem, active⟩ := prepare_offsets s 0#64 48#64 4 5 live
    have ready : SquarePrepared s (execute [leaWord .rdi .rsp 0#64 4, move .rsi .rdi, leaWord .rdx .rsp 48#64 5] s)
        (s.regs.get .rsp + 0#64) (s.regs.get .rsp + 48#64) :=
      ⟨d, l, r, sp, saved, by simpa using pc, mem, active⟩
    simpa [squareArgs, squareSource, squareDest, even] using ready
  · obtain ⟨l, r, d, sp, saved, pc, mem, active⟩ := prepare_offsets s 48#64 0#64 5 4 live
    have ready : SquarePrepared s (execute [leaWord .rdi .rsp 48#64 5, move .rsi .rdi, leaWord .rdx .rsp 0#64 4] s)
        (s.regs.get .rsp + 48#64) (s.regs.get .rsp + 0#64) :=
      ⟨d, l, r, sp, saved, by simpa using pc, mem, active⟩
    simpa [squareArgs, squareSource, squareDest, even] using ready

end Crypto.BlsFpPow.X86_64.Standard
