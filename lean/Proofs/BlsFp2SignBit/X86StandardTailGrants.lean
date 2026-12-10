import Proofs.BlsFp2SignBit.X86StandardSuffixTrace
import Proofs.BlsFp2SignBit.X86StandardResult

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.BlsFpCanonical.X86_64.StandardCall (window pop_offset)
open Crypto.HMACSHA256.X86_64 (staticEvents frameReturnEvents frame_return_events returnSlots returnCode)
open Crypto.HMACSHA256 (regionSlice)

private theorem second_of_zip {α β : Type} {xs : List α} {ys : List β} {pair : α × β}
    (inZip : pair ∈ xs.zip ys) : pair.2 ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at inZip
  | cons x rest ih =>
    cases ys with
    | nil => simp at inZip
    | cons y tail =>
      rcases List.mem_cons.mp inZip with same | later
      · exact List.mem_cons.mpr (.inl (congrArg Prod.snd same))
      · exact List.mem_cons_of_mem _ (ih later)

private theorem static_access {pc : Val} {ops : List Instr} {groups : List (List DataAccess)}
    {e : Event} {a : DataAccess} (seen : e ∈ staticEvents pc ops groups) (member : a ∈ e.2.2) :
    ∃ found ∈ groups, a ∈ found :=
  ⟨e.2.2, second_of_zip (second_of_zip seen), member⟩

private theorem fold_access {n : Nat} {pc address : Val} {e : Event} {a : DataAccess}
    (seen : e ∈ foldEvents n pc address) (member : a ∈ e.2.2) :
    ∃ i < n, a = ⟨false, address + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction n generalizing pc address with
  | zero => cases seen
  | succ n ih =>
    rcases List.mem_append.mp seen with first | later
    · obtain ⟨group, held, belongs⟩ := static_access first member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl
      · exact ⟨0, by omega, by simpa using List.mem_singleton.mp belongs⟩
      · cases belongs
    · obtain ⟨i, fits, place⟩ := ih later
      refine ⟨i + 1, by omega, ?_⟩
      rw [place, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]

theorem select_grants {base : Val} {c : Invocation base} {s : Cpu} (ready : BeforeSelect c s)
    {e : Event} (seen : e ∈ observations selectSign s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (within : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  rw [suffix_observations s ready.live, suffixEvents] at seen
  rcases List.mem_append.mp seen with scan | emit
  · rcases List.mem_append.mp scan with init | fold
    · obtain ⟨group, held, belongs⟩ := static_access init member
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at held
      subst group
      cases belongs
    · obtain ⟨i, fits, form⟩ := fold_access fold member
      have region : s.regs.get .rbp + 48#64 + BitVec.ofNat 64 (8 * i) =
          (inputRegion c.cpu).base + BitVec.ofNat 64 (48 + 8 * i) := by
        rw [ready.input, BitVec.ofNat_add, BitVec.add_assoc]
      rw [form, region] at within ⊢
      exact window false c.inputValid c.readInput (48 + 8 * i) 8
        (by change 48 + 8 * i + 8 ≤ 96; omega) p within
  · obtain ⟨group, held, belongs⟩ := static_access emit member
    simp only [emitAccesses, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · cases belongs
    · have form := List.mem_singleton.mp belongs
      have locate : s.regs.get .rsp = (wideStack c.cpu).base + 288#64 := ready.sp
      rw [form, locate] at within ⊢
      exact window false c.stackValid c.readStack 288 8 (by decide : 288 + 8 ≤ 352) p within
    · cases belongs
    · have form := List.mem_singleton.mp belongs
      rw [form, ready.output, ← BitVec.add_zero (outputRegion c.cpu).base] at within ⊢
      exact window true c.outputValid c.writeOutput 0 8 (by decide : 0 + 8 ≤ 8) p within
    · cases belongs

theorem restore_base (s : Cpu) : (localSign s).base + 8#64 = (wideStack s).base + 296#64 := by
  change (wideStack s).base + 288#64 + 8#64 = _
  rw [BitVec.add_assoc, show 288#64 + 8#64 = 296#64 by decide +kernel]

theorem restore_grants {base : Val} {c : Invocation base} {s : Cpu}
    (live : s.ms = none) (sp : stack s = (localSign c.cpu).base)
    {e : Event} (seen : e ∈ observations (returnCode 8 4) s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (within : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  change e ∈ Crypto.HMACSHA256.X86_64.rangeEvents
    (returnCode Crypto.HMACSHA256.X86_64.HmacRoutine.key.locals
      Crypto.HMACSHA256.X86_64.HmacRoutine.key.allocLength) s at seen
  rw [frame_return_events .key _ live, frameReturnEvents] at seen
  rcases List.mem_cons.mp seen with rfl | pops
  · cases member
  · obtain ⟨i, bound, form⟩ := pop_offset returnSlots _ _ pops member
    change i ≤ 6 at bound
    change a = ⟨false, s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * i), 8⟩ at form
    have locate : s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * i) =
        (wideStack c.cpu).base + BitVec.ofNat 64 (296 + 8 * i) := by
      rw [show s.regs.get .rsp = _ from sp, restore_base, BitVec.ofNat_add, BitVec.add_assoc]
    rw [form, locate] at within ⊢
    exact window false c.stackValid c.readStack (296 + 8 * i) 8
      (by change 296 + 8 * i + 8 ≤ 352; omega) p within

end Crypto.BlsFp2SignBit.X86_64.StandardCall
