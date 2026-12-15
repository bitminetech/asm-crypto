import Proofs.BlsG2Add.X86SelectorReplay
import Proofs.BlsG2Add.X86Identity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append load_word_effect)
open Crypto.BlsG2Double.X86_64 (testWord)

def CanReadQ (a : Authority) (p : Val) : Prop :=
  ∀ q, DataByte ⟨false,p,8⟩ q → canonical q = true ∧ a.readable q

def CanWriteQ (a : Authority) (p : Val) : Prop :=
  ∀ q, DataByte ⟨true,p,8⟩ q → canonical q = true ∧ a.writable q

theorem selector_grants_append (a : Authority) (head tail : List Instr) (s : Cpu) :
    selectorGrants a (head ++ tail) s ↔ selectorGrants a head s ∧ selectorGrants a tail (execute head s) := by
  induction head generalizing s with
  | nil => simp [selectorGrants,execute]
  | cons i rest ih =>
    simp only [List.cons_append,selectorGrants]
    rw [ih]
    exact and_assoc.symm

theorem selector_events_append (head tail : List Instr) (s : Cpu) :
    selectorEvents (head ++ tail) s = selectorEvents head s ++ selectorEvents tail (execute head s) := by
  induction head generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append,selectorEvents]
    rw [ih]
    try rfl

private theorem read_grant (a : Authority) (p : Val) (allowed : CanReadQ a p)
    (q : DataAccess) (found : q ∈ [⟨false,p,8⟩]) (r : Val) (within : DataByte q r) :
    canonical r = true ∧ (if q.write then a.writable r else a.readable r) := by
  obtain rfl := List.mem_singleton.mp found
  exact allowed r within

private theorem ea_reg (s : Cpu) (r : GPR) (pc : Val) : (fromReg r).addr s pc = s.regs.get r := by
  simp [fromReg,Ea.addr,Ea.offset,show (0 : Val) = 0#64 from rfl]

theorem compare_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (left : CanReadQ a (s.regs.get .rcx)) (right : CanReadQ a (s.regs.get .rdx)) :
    selectorGrants a comparePair s := by
  let next := step (loadQ .r8 (fromReg .rcx) 3) s
  have load : next = _ := load_word_effect s .r8 .rcx 0 3 live
  have addr : next.regs.get .rdx = s.regs.get .rdx := by rw [load]; exact Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .rdx by decide)
  have firstObs : access s (loadQ .r8 (fromReg .rcx) 3) = some [⟨false,s.regs.get .rcx,8⟩] := by
    change some ([⟨false,(fromReg .rcx).addr s (s.rip+3#64),8⟩] : List DataAccess) = _
    rw [ea_reg]
  have secondObs : access next ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)),3⟩ =
      some [⟨false,s.regs.get .rdx,8⟩] := by
    change some ([⟨false,(fromReg .rdx).addr next (next.rip+3#64),8⟩] : List DataAccess) = _
    rw [ea_reg,addr]
  refine ⟨⟨_,firstObs,read_grant _ _ left⟩,⟨_,secondObs,read_grant _ _ right⟩,?_,?_,?_,trivial⟩ <;>
    exact ⟨[],rfl,by simp⟩

theorem scan_grants (a : Authority) (s : Cpu)
    (read : CanReadQ a (s.regs.get .rcx)) : selectorGrants a testWord s := by
  refine ⟨⟨[⟨false,s.regs.get .rcx,8⟩],?_,read_grant _ _ read⟩,⟨[],rfl,by simp⟩,trivial⟩
  change some ([⟨false,(fromReg .rcx).addr s (s.rip+3#64),8⟩] : List DataAccess) = _
  rw [ea_reg]

theorem mask_grants (a : Authority) (s : Cpu) (r : GPR) : selectorGrants a (maskCode r) s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem cmp_grants (a : Authority) (s : Cpu) (l r : Val) (dst : GPR) (live : s.ms = none)
    (left : ∀ i : Fin 12, CanReadQ a (s.regs.get .rsp+l+BitVec.ofNat 64 (8 * i.val)))
    (right : ∀ i : Fin 12, CanReadQ a (s.regs.get .rsp+r+BitVec.ofNat 64 (8 * i.val))) :
    selectorGrants a (compareCode l r dst) s := by
  let init := comparisonInit s l r
  obtain ⟨lp,rp,_,_,_,online⟩ := comparison_init s l r live
  have body (n : Nat) (hi : n ≤ 12) : selectorGrants a (List.replicate n comparePair).flatten init := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [show List.replicate (n+1) comparePair = List.replicate n comparePair ++ [comparePair] from
        List.replicate_succ',List.flatten_append,selector_grants_append,compare_repeats]
      have folded := compare_fold init online n
      refine ⟨ih (by omega),compare_grants a _ folded.live ?_ ?_⟩
      · rw [folded.left,show init.regs.get .rcx = _ from lp]
        exact left ⟨n,by omega⟩
      · rw [folded.right,show init.regs.get .rdx = _ from rp]
        exact right ⟨n,by omega⟩
  unfold compareCode
  rw [selector_grants_append]
  refine ⟨?_,?_⟩
  · rw [selector_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,body 12 (by decide)⟩
  · exact mask_grants _ _ _

theorem scan_data (a : Authority) (s : Cpu) (r d : GPR) (live : s.ms = none)
    (read : ∀ i : Fin 12, CanReadQ a (s.regs.get r+192#64+BitVec.ofNat 64 (8 * i.val))) :
    selectorGrants a (scanCode r d) s := by
  let init := scanStart s r
  have begin := scan_start s r live
  have atFirst : init.regs.get .rcx = s.regs.get r+192#64 := by
    change scanStart s r = _ at begin
    rw [show init = _ from begin]
    simp [Regs.get_set_ne,Regs.get_set_same]
  have running : init.ms = none := by rw [show init = _ from begin]; exact live
  have body (n : Nat) (hi : n ≤ 12) : selectorGrants a (List.replicate n testWord).flatten init := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [show List.replicate (n+1) testWord = List.replicate n testWord ++ [testWord] from
        List.replicate_succ',List.flatten_append,selector_grants_append,scan_repeats]
      refine ⟨ih (by omega),scan_grants a _ ?_⟩
      rw [(scanned_fold init running n).cursor,atFirst]
      exact read ⟨n,by omega⟩
  unfold scanCode
  apply (selector_grants_append a _ _ _).mpr
  refine ⟨(selector_grants_append a (scanInit r) _ _).mpr ⟨?_,body 12 (by decide)⟩,mask_grants _ _ _⟩
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem exact_replay_selectors :
    checkSelector 200 (compareCode 192 288 .r14) = true ∧
    checkSelector 436 (compareCode 384 480 .r15) = true ∧
    checkSelector 1260 (scanCode .rbx .r10) = true ∧
    checkSelector 1367 (scanCode .rbp .r11) = true ∧
    checkSelector 1474 fillCode = true ∧
    checkSelector 1784 selectCycle = true ∧
    checkSelector 1863 release = true := by cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with | mk fast => cases fast <;> decide +kernel

end Crypto.BlsG2Add.X86_64
