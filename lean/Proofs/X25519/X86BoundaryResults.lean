import Proofs.X25519.X86AffineFrame
import Proofs.X25519.X86CallerBody
import Proofs.X25519.X86ReductionFrame

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg byteView byteView_read)
open Crypto.X25519.Add.X86_64 (resultWords memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.Keccak256 (byteLength)

private theorem body_extent {base : Val} (call : Invocation base) :
    inverseArea ((enter call.cpu).regs.get .rsp) = regionSlice (allocation call.cpu) 0 720 := by
  unfold inverseArea regionSlice
  rw [call.localBase]
  change (⟨(allocation call.cpu).base + 208#64 - 208#64, 720⟩ : Region) = _
  rw [BitVec.add_sub_cancel]
  simp

private theorem outside_body {base : Val} (call : Invocation base) (p : Val)
    (off : ¬(allocation call.cpu).Contains p) :
    ¬(inverseArea ((enter call.cpu).regs.get .rsp)).Contains p := by
  rw [body_extent call]
  exact fun inside => off (regionSlice_inside _ _ _ call.allocationValid (by change 720 ≤ 776; decide) _ inside)

private theorem cells_of_read {a b : Mem} {p : Val} (same : a.read p = b.read p) :
    (byteView a).cells p = (byteView b).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, same]

private theorem preserved_word {a b : Mem} {base : Val}
    (same : ∀ i < 8, a.read (base + BitVec.ofNat 64 i) = b.read (base + BitVec.ofNat 64 i)) :
    a.readSize .q base = b.readSize .q base :=
  Mem.readN_congr _ _ _ 8 same

private theorem after_store_outside (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 40#64) = true) (p : Val)
    (outside : 32 ≤ (p - s.regs.get .rbp).toNat) : (finishOutput s).mem.read p = s.mem.read p := by
  have mem := (finishOutput_effect s live target).1
  rw [← byteView_read, ← byteView_read]
  apply read8_of_cell p
  rw [mem]
  by_cases zero : zeroProbe (resultWords s) = 0#64
  · rw [if_pos zero]
  · rw [if_neg zero]
    change (storeWords (byteView s.mem) (s.regs.get .rbp) (resultWords s)).cells p = _
    rw [storeWords_eq]
    exact writeWords_outside _ _ _ _ _ outside

theorem Invocation.returnApart {base : Val} (c : Invocation base) :
    (allocation c.cpu).Disjoint (returnRegion c.cpu) := by
  intro p hit
  have ends := frame_base_end (c.cpu.regs.get .rsp) 776 c.stackRoom
  have stack := hit.1.2
  have linkage := hit.2.1
  change p.toNat < (c.cpu.regs.get .rsp - 776#64).toNat + 776 at stack
  change (c.cpu.regs.get .rsp).toNat ≤ p.toNat at linkage
  change (c.cpu.regs.get .rsp - 776#64).toNat + 776 = (c.cpu.regs.get .rsp).toNat at ends
  omega

theorem Invocation.enteredWords {base : Val} (c : Invocation base) :
    scalarWords (enter c.cpu) = scalarWords c.cpu ∧ coordinateWords (enter c.cpu) = coordinateWords c.cpu := by
  have regs : (enter c.cpu).regs = c.cpu.regs.set .rsp (c.cpu.regs.get .rsp - 568#64) :=
    (entry_frame _ c.live).1
  have mem : (enter c.cpu).mem = Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6 :=
    (entry_frame _ c.live).2.1
  have keep (start : Val) (extent : (⟨start, 32⟩ : Region).Valid)
      (separate : (allocation c.cpu).Disjoint ⟨start, 32⟩) :
      memoryWords (enter c.cpu) start = memoryWords c.cpu start := by
    rw [words_byteView, words_byteView]
    apply readWords_of_cells
    intro j hj
    let p := start + BitVec.ofNat 64 j
    have notStack : ¬(allocation c.cpu).Contains p :=
      fun h => separate p ⟨h, caller_region_contains_offset _ extent j hj⟩
    have away : 48 ≤ (p - savedBase c.cpu).toNat := by
      have raw := c.slotOutside p notStack 520 48 (by decide)
      have loc : (enter c.cpu).regs.get .rsp + BitVec.ofNat 64 520 = savedBase c.cpu := by
        rw [c.localBase, savedBase, BitVec.add_assoc]
        change c.cpu.regs.get .rsp - 776#64 + BitVec.ofNat 64 728 = c.cpu.regs.get .rsp - 48#64
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rwa [loc] at raw
    have same := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry c.cpu p away
    rw [Crypto.HMACSHA256.X86_64.frame_saved_memory, ← mem] at same
    exact cells_of_read same
  constructor
  · unfold scalarWords
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact keep _ c.scalarValid c.scalarApart
  · unfold coordinateWords
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact keep _ c.coordinateValid c.coordinateApart

structure ScalarResult {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : (out.regs.get .rax, (memoryWords out (call.cpu.regs.get .rdx)).bytes) =
    let expected := referenceResult (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes
      (memoryWords call.cpu (call.cpu.regs.get .rdx)).bytes
    (BitVec.ofNat 64 expected.1.code, expected.2)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  pc : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = call.cpu.regs.get (savedReg j)
  live : out.ms = none
  frame : ∀ p, ¬(allocation call.cpu).Contains p → ¬(outputRegion call.cpu).Contains p →
    out.mem.read p = call.cpu.mem.read p

theorem scalar_result {base : Val} (call : Invocation base) :
    ∃ product, AffineBody base call.authority (enter call.cpu) product ∧
      ScalarResult call (restored (finishOutput (reducedOutput product))) := by
  let entered := enter call.cpu
  have setup := call.inputEntry
  have position : entered.rip = base + 17#64 := by
    have pc : entered.rip = call.cpu.rip + 17#64 := (entry_frame _ call.live).2.2.1
    exact pc.trans (congrArg (· + 17#64) call.entry)
  obtain ⟨product, body⟩ := run_affine_body setup position call.inputReady call.inverseArea
    call.inputInverse call.inverseRights call.tableRights
  let reduced := reducedOutput product
  let result := finishOutput reduced
  let out := restored result
  obtain ⟨dest, sp, pc, mem, live⟩ := reduced_output_frame product body.live
  have readyPC : reduced.rip = base + 1044#64 := by
    rw [show reduced.rip = _ from pc, body.pc, BitVec.add_assoc]
    rfl
  have target : canonical (reduced.rip + 40#64) = true := by
    rw [readyPC, BitVec.add_assoc]
    have h := (call.images.topRights.code 1084 (by decide +kernel)).1
    exact h
  have bodyDst : product.regs.get .rbp = call.cpu.regs.get .rdx := by
    rw [body.destination]
    have regs := (entry_frame call.cpu call.live).1
    change (enter call.cpu).regs = _ at regs
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have outputPtr : reduced.regs.get .rbp = call.cpu.regs.get .rdx := dest.trans bodyDst
  have first_mem (p : Val) (off : ¬(allocation call.cpu).Contains p) : reduced.mem.read p = call.cpu.mem.read p := by
    rw [show reduced.mem = _ from mem]
    exact (body.outside setup call.inverseArea p (outside_body call p off)).trans (call.entryOutside p off)
  have dstKeeps (p : Val) (outside : ¬(outputRegion call.cpu).Contains p) : result.mem.read p = reduced.mem.read p := by
    have far := caller_outside_delta _ call.outputValid p outside
    have gap : 32 ≤ (p - reduced.regs.get .rbp).toNat := by rw [outputPtr]; exact far
    exact after_store_outside reduced live target p gap
  have outputBefore : readWords (byteView reduced.mem) (reduced.regs.get .rbp) =
      memoryWords call.cpu (call.cpu.regs.get .rdx) := by
    rw [outputPtr, words_byteView]
    apply readWords_of_cells
    intro j hj
    exact cells_of_read (first_mem _ (fun h =>
      call.outputApart _ ⟨h, caller_region_contains_offset _ call.outputValid j hj⟩))
  have coords := body.coordinate
  obtain ⟨hs, hu⟩ := call.enteredWords
  rw [hs, hu] at coords
  have refines := output_contract reduced live target coords
  let expected := referenceResult (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes
    (memoryWords call.cpu (call.cpu.regs.get .rdx)).bytes
  have written : (result.regs.get .rax, (memoryWords result (call.cpu.regs.get .rdx)).bytes) =
      (BitVec.ofNat 64 expected.1.code, expected.2) := by
    rw [words_byteView, ← outputPtr]
    dsimp only at refines
    rwa [outputBefore] at refines
  have resultSP : result.regs.get .rsp = call.cpu.regs.get .rsp - 568#64 :=
    (finishOutput_effect reduced live target).2.2.1.trans (sp.trans (body.stack.trans
      (by rw [show entered.regs = _ from (entry_frame _ call.live).1, Regs.get_set_same])))
  have resultLive : result.ms = none := (finishOutput_effect reduced live target).2.2.2.1
  have link : result.mem.readSize .q (call.cpu.regs.get .rsp) = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) := by
    apply preserved_word
    intro j hj
    have inside := caller_region_contains_offset _ call.returnValid j hj
    have gap : ¬(outputRegion call.cpu).Contains (call.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      fun h => call.resultReturn _ ⟨h, inside⟩
    exact (dstKeeps _ gap).trans (first_mem _ (fun h => call.returnApart _ ⟨h, inside⟩))
  have keptSaved (j : Fin 6) :
      result.mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset j)) =
        call.cpu.regs.get (savedReg j) := by
    rw [← saved_frame_word call.cpu call.live j]
    apply preserved_word
    intro k hk
    let p := savedBase call.cpu + BitVec.ofNat 64 (savedOffset j) + BitVec.ofNat 64 k
    let area := allocation call.cpu
    let saved := regionSlice area 728 48
    have atSaved : saved.base = savedBase call.cpu := by
      unfold saved regionSlice area allocation savedBase Crypto.HMACSHA256.stackRegion
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have fit : savedOffset j + k < 48 := by unfold savedOffset; have := j.isLt; omega
    have member : saved.Contains p := by
      change saved.Contains (savedBase call.cpu + BitVec.ofNat 64 (savedOffset j) + BitVec.ofNat 64 k)
      rw [← atSaved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ call.allocationValid (by change 776 ≤ 776; decide)) _ fit
    have inArea : area.Contains p :=
      regionSlice_inside _ _ _ call.allocationValid (by change 776 ≤ 776; decide) p member
    have apart : ¬(inverseArea ((enter call.cpu).regs.get .rsp)).Contains p := by
      rw [body_extent call]
      exact fun h => regionSlices_disjoint area 0 720 728 48 call.allocationValid (by decide)
        (by change 776 ≤ 776; decide) p ⟨h, member⟩
    have front :=  setup.keeps_outside p (fun off h => by
      let localSlot := regionSlice area (208 + off) 32
      have fits : 208 + off + 32 ≤ area.bytes := by change _ ≤ 776; omega
      have good := regionSlice_valid _ _ _ call.allocationValid fits
      have notLocal : ¬localSlot.Contains p :=
        fun hp => (regionSlices_disjoint area (208 + off) 32 728 48 call.allocationValid (by omega)
          (by change 776 ≤ 776; decide)) p ⟨hp, member⟩
      have gap := caller_outside_delta _ good p notLocal
      have addr : localSlot.base = entered.regs.get .rsp + BitVec.ofNat 64 off := by
        unfold localSlot regionSlice
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← call.localBase]
      rwa [addr] at gap)
    have apartOutput : ¬(outputRegion call.cpu).Contains p := fun h => call.outputApart p ⟨inArea, h⟩
    exact (dstKeeps p apartOutput).trans ((congrArg (fun m : Mem => m.read p) mem).trans
      ((body.outside setup call.inverseArea p apart).trans front))
  obtain ⟨outSP, outPC, saved, status, memory, _, awake⟩ :=
    restore_registers call.cpu result resultLive resultSP keptSaved link call.returnCanonical
  refine ⟨product, body, ⟨?_, outSP, outPC, saved, awake, ?_⟩⟩
  · rw [show out.regs.get .rax = _ from status, memoryWords, show out.mem = _ from memory, ← memoryWords]
    exact written
  · intro p offStack offDst
    exact (congrArg (fun m : Mem => m.read p) memory).trans
      ((dstKeeps p offDst).trans (first_mem p offStack))

end Crypto.X25519.Ladder.X86_64
