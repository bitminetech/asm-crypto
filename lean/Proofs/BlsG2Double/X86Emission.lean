import Proofs.BlsG2Double.X86Context
import Proofs.BlsG2Double.X86SelectAll
import Proofs.BlsG2Double.Output

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append load_word_effect)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)

def tested (s : Cpu) := execute zeroTest s
def emitted (s : Cpu) := execute select (tested s)

theorem tested_effect {base : Val} {c : Invocation base} {s : Cpu} (atTail : AtWrapper c s zeroOffset) :
    let out := tested s
    Pointers (layout c.cpu) out ∧ out.ms = none ∧
      out.rip = base+BitVec.ofNat 64 selectionOffset ∧
      out.mem = s.mem := by
  have life := atTail.ready.live
  have scan := scan_effect s life
  have effect : tested s = step compare (scanned s) := by
    unfold tested
    rw [zero_split,execute_append]
    rfl
  rw [effect]
  change _ ∧ _ ∧ _ ∧ _
  unfold compare
  rw [step_test_reg_reg (s := scanned s) (len := 3) .q .rax .rax (show Live (scanned s) from scan.live)]
  refine ⟨⟨(scan.kept .rbp (by decide) (by decide)).trans atTail.ready.pointers.source,
    (scan.kept .rbx (by decide) (by decide)).trans atTail.ready.pointers.destination,
    (scan.kept .rsp (by decide) (by decide)).trans atTail.ready.pointers.workspace⟩,scan.live,?_,scan.memory⟩
  rw [scan.pc, atTail.ready.pc, BitVec.add_assoc, BitVec.add_assoc]
  change base + (BitVec.ofNat 64 zeroOffset + BitVec.ofNat 64 96) = _
  rw [← BitVec.ofNat_add]
  rfl

private theorem one_grant (auth : Authority) (write : Bool) (addr : Val)
    (rights : ∀ j < 8, canonical (addr+BitVec.ofNat 64 j) = true ∧
      (if write then auth.writable else auth.readable) (addr+BitVec.ofNat 64 j)) :
    ∀ a ∈ ([⟨write,addr,8⟩] : List DataAccess), ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then auth.writable p else auth.readable p) := by
  intro a present p inside
  obtain rfl := List.mem_singleton.mp present
  obtain ⟨j,range,rfl⟩ := inside
  cases write <;> exact rights j range

private theorem scan_grants (auth : Authority) (s : Cpu) (n : Nat) (live : s.ms = none)
    (rights : ∀ j < 8*n, canonical (s.regs.get .rcx+BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rcx+BitVec.ofNat 64 j)) :
    DataGrants auth (List.replicate n testWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,data_grants_append]
    refine ⟨⟨⟨_,rfl,?_⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
    · apply one_grant
      intro j small
      simpa [fromReg,Ea.addr,Ea.offset] using rights j (by omega)
    apply ih _ (by rw [fold_effect s live]; exact live)
    intro j fit
    have addr : (execute testWord s).regs.get .rcx = s.regs.get .rcx+8#64 := by
      rw [fold_effect s live,Regs.get_set_same]
    rw [addr, show 8#64 = BitVec.ofNat 64 8 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact rights (8+j) (by omega)

theorem zero_grants {base : Val} (c : Invocation base) {s : Cpu} (atTail : AtWrapper c s zeroOffset) :
    DataGrants c.authority zeroTest s := by
  rw [zero_split, data_grants_append, scanCode, data_grants_append]
  refine ⟨⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
  have live := atTail.ready.live
  apply scan_grants _ _ 12 (by rw [start_effect _ live]; exact live)
  intro j fit
  have src : (execute scanInit s).regs.get .rcx = (layout c.cpu).source+192#64 := by
    rw [start_effect _ live,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,atTail.ready.pointers.source]
  rw [src,show 192#64 = BitVec.ofNat 64 192 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.readSource _ (caller_region_contains_offset _ c.sourceValid _ (by change 192+j < 288; omega))

private theorem per_word_grants {base : Val} (c : Invocation base) {s : Cpu} (ptr : Pointers (layout c.cpu) s)
    (live : s.ms = none) (i : Nat) (fits : i < 36) :
    DataGrants c.authority (selectWord i) s := by
  let off := 8*i
  let readNew := Crypto.Poly1305.X86_64.loadWord .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8)
  let readOld := Crypto.Poly1305.X86_64.loadWord .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7)
  let cmove : Instr := ⟨.cmov .e .q .rax (.reg .r9),4⟩
  let a := step readNew s
  let b := step readOld a
  let t := step cmove b
  have effA : a = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp+BitVec.ofNat 64 (96+off))),
      rip := s.rip+BitVec.ofNat 64 (if 96 + off < 128 then 5 else 8)} :=
    load_word_effect s .rax .rsp _ (if 96 + off < 128 then 5 else 8) live
  have effB := load_word_effect a .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7)
    ((congrArg Cpu.ms effA).trans live)
  have effT := cmove_effect b ((congrArg Cpu.ms effB).trans ((congrArg Cpu.ms effA).trans live))
  have newAddr : s.regs.get .rsp+BitVec.ofNat 64 (96+off) = (workRegion (layout c.cpu)).base+BitVec.ofNat 64 (96+off) := by
    rw [ptr.workspace]; rfl
  have oldAddr : a.regs.get .rbp+BitVec.ofNat 64 off = (layout c.cpu).source+BitVec.ofNat 64 off := by
    rw [effA,Regs.get_set_ne _ _ _ _ (by decide),ptr.source]
  have outAddr : t.regs.get .rbx+BitVec.ofNat 64 off = (layout c.cpu).destination+BitVec.ofNat 64 off := by
    change (step cmove (step readOld a)).regs.get .rbx+BitVec.ofNat 64 off = _
    rw [effT,Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [b]
    rw [effB,Regs.get_set_ne _ _ _ _ (by decide),
      effA,Regs.get_set_ne _ _ _ _ (by decide),ptr.destination]
  refine ⟨⟨[⟨false,s.regs.get .rsp+BitVec.ofNat 64 (96+off),8⟩],?_ ,?_⟩,
    ⟨[⟨false,a.regs.get .rbp+BitVec.ofNat 64 off,8⟩],?_,?_⟩,
    ⟨[],rfl,by simp⟩,⟨[⟨true,t.regs.get .rbx+BitVec.ofNat 64 off,8⟩],?_,?_⟩,trivial⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.Poly1305.X86_64.loadWord, fromReg, Ea.addr, Ea.offset, Size.bytes, a, b, t, off, cmove, readOld, readNew]
  · apply one_grant
    intro j range
    rw [newAddr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.readStack _ (work_inside c _ (caller_region_contains_offset _ (layout_valid c).work _ (by
      change 96+8*i+j < 480; omega)))
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.Poly1305.X86_64.loadWord, fromReg, Ea.addr, Ea.offset, Size.bytes, a, b, t, off, cmove, readOld, readNew]
  · apply one_grant
    intro j range
    rw [oldAddr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.readSource _ (caller_region_contains_offset _ c.sourceValid _ (by change 8*i+j < 288; omega))
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.Poly1305.X86_64.saveWord, fromReg, Ea.addr, Ea.offset, Size.bytes, a, b, t, off, cmove, readOld, readNew]
  · apply one_grant
    intro j range
    rw [outAddr,BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ (by change 8*i+j < 288; omega))

theorem selection_slots {base : Val} (c : Invocation base) {s : Cpu} (ptr : Pointers (layout c.cpu) s) :
    SelectionSlots s := by
  have computedEq : computed s = computedBase (layout c.cpu) := by rw [computed,ptr.workspace]; rfl
  have subregion : pointRegion (computedBase (layout c.cpu)) = slice (workRegion (layout c.cpu)) 96 288 := rfl
  have space := (layout_valid c).work
  have good : (pointRegion (computedBase (layout c.cpu))).Valid := by
    rw [subregion]
    exact slice_valid _ 96 288 space (by change 384 ≤ 480; decide) (by decide)
  have apart : (pointRegion (layout c.cpu).destination).Disjoint (pointRegion (computedBase (layout c.cpu))) := by
    intro p both
    have small := both.2
    rw [subregion] at small
    exact c.stackOutput p ⟨work_inside c p (slice_inside _ 96 288 space
      (by change 384 ≤ 480; decide) (by decide) p small),both.1⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [ptr.destination]; exact c.outputValid
  · rw [ptr.source]; exact c.sourceValid
  · rw [computedEq]; exact good
  · rw [ptr.destination,ptr.source]; exact .inr c.aliases
  · rw [ptr.destination,computedEq]; exact apart

theorem output_grants {base : Val} (c : Invocation base) {s : Cpu} (ptr : Pointers (layout c.cpu) s)
    (live : s.ms = none) (n : Nat) (fits : n ≤ 36) : DataGrants c.authority (words n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [words_succ,data_grants_append]
    have prior := select_all s live (selection_slots c ptr) n (by omega)
    exact ⟨ih (by omega),per_word_grants c ⟨prior.input.trans ptr.source,
      prior.output.trans ptr.destination,prior.work.trans ptr.workspace⟩ prior.live n (by omega)⟩

end Crypto.BlsG2Double.X86_64
