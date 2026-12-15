import Proofs.BlsG2Add.X86SelectLatch
import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6200000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Double (later_read)
open Crypto.BlsG2Double (pointRegion)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

structure SelectorReady (s : Cpu) : Prop where
  index : s.regs.get .rcx = 0#64
  live : s.ms = none
  canonicalPC : canonical s.rip = true
  output : (pointRegion (s.regs.get .r12)).Valid
  inBounds (r : GPR) (off : Val) :
    (r,off) ∈ ([(.r13,0),(.rsp,0),(.rsp,768),(.rbx,0),(.rbp,0)] : List (GPR × Val)) →
      (pointRegion (s.regs.get r+off)).Valid
  aliases (r : GPR) (off : Val) :
    (r,off) ∈ ([(.r13,0),(.rsp,0),(.rsp,768),(.rbx,0),(.rbp,0)] : List (GPR × Val)) →
    s.regs.get .r12 = s.regs.get r+off ∨ (pointRegion (s.regs.get .r12)).Disjoint (pointRegion (s.regs.get r+off))

def selectionCPU : Nat → Cpu → Cpu
  | 0,s => s
  | n+1,s => execute selectCycle (selectionCPU n s)

def sourceWord (s : Cpu) (r : GPR) (off : Val) (i : Nat) : Val :=
  s.mem.readSize .q (s.regs.get r+off+BitVec.ofNat 64 (8 * i))

def selectorWord (s : Cpu) (i : Nat) : Val :=
  mixed (mixed (mixed (mixed (sourceWord s .r13 0 i) (sourceWord s .rsp 0 i) (s.regs.get .r15))
    (sourceWord s .rsp 768 i) (s.regs.get .r14)) (sourceWord s .rbx 0 i) (s.regs.get .r11))
    (sourceWord s .rbp 0 i) (s.regs.get .r10)

structure SelectionPrefix (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .r12) (selectorWord s) n
  kept (r : GPR) : r ≠ .rax → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r
  index : t.regs.get .rcx = BitVec.ofNat 64 (8*n)
  pc : t.rip = if n = 36 then s.rip+79#64 else s.rip
  live : t.ms = none

theorem selector_loop (s : Cpu) (ready : SelectorReady s) (n : Nat) (fit : n ≤ 36) :
    SelectionPrefix s (selectionCPU n s) n := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ _ _ => rfl,ready.index,rfl,ready.live⟩
  | succ n ih =>
    let prev := selectionCPU n s
    have before := ih (by omega)
    have here : prev.rip = s.rip := by rw [show prev.rip = _ from before.pc,if_neg (by omega : n ≠ 36)]
    have step := selection_step prev before.live (here.symm ▸ ready.canonicalPC)
    have source (r : GPR) (off : Val)
        (listed : (r,off) ∈ ([(.r13,0),(.rsp,0),(.rsp,768),(.rbx,0),(.rbp,0)] : List (GPR × Val)))
        (na : r ≠ .rax) (nd : r ≠ .rdx) (nc : r ≠ .rcx) :
        prev.mem.readSize .q (atWord prev r off) = sourceWord s r off n := by
      rw [atWord,before.kept r na nd nc,before.index]
      unfold sourceWord
      rw [show s.regs.get r+BitVec.ofNat 64 (8 * n)+off =
          s.regs.get r+off+BitVec.ofNat 64 (8 * n) by bv_omega,
        byteView_read64,byteView_read64,before.memory]
      exact later_read _ _ _ _ _ n 36 ready.output (ready.inBounds r off listed)
        (ready.aliases r off listed) (by omega) (by omega)
    have numerical : selectedWordAt prev = selectorWord s n := by
      unfold selectedWordAt selectorWord
      dsimp only
      rw [source .r13 0 (by decide) (by decide) (by decide) (by decide),
        source .rsp 0 (by decide) (by decide) (by decide) (by decide),
        source .rsp 768 (by decide) (by decide) (by decide) (by decide),
        source .rbx 0 (by decide) (by decide) (by decide) (by decide),
        source .rbp 0 (by decide) (by decide) (by decide) (by decide),
        before.kept .r15 (by decide) (by decide) (by decide),
        before.kept .r14 (by decide) (by decide) (by decide),
        before.kept .r11 (by decide) (by decide) (by decide),
        before.kept .r10 (by decide) (by decide) (by decide)]
    change SelectionPrefix s (execute selectCycle prev) (n+1)
    refine ⟨?_,fun r a b c => (step.kept r a b c).trans (before.kept r a b c),?_,?_,step.live⟩
    · rw [step.memory,numerical,byteView_write64,before.memory,atWord,
        before.kept .r12 (by decide) (by decide) (by decide),before.index,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      rfl
    · rw [step.index,before.index,Nat.mul_succ,BitVec.ofNat_add]
    · have final : prev.regs.get .rcx+8#64 = 288#64 ↔ n+1 = 36 := by
        rw [before.index,← show BitVec.ofNat 64 8 = 8#64 from rfl,← BitVec.ofNat_add,← BitVec.toNat_inj,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change 8 * n + 8 = 288 ↔ _
        omega
      rw [step.pc,here]
      by_cases last : n+1 = 36
      · rw [if_pos (final.mpr last),if_pos last]
      · rw [if_neg (fun h => last (final.mp h)),if_neg last]

theorem selector_output_word (s : Cpu) (ready : SelectorReady s) (i : Fin 36) :
    wordAt (byteView (selectionCPU 36 s).mem) (s.regs.get .r12) i.val = selectorWord s i.val := by
  rw [(selector_loop s ready 36 (by decide)).memory]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

end Crypto.BlsG2Add.X86_64
