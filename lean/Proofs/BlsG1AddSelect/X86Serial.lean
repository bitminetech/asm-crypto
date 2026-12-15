import Proofs.BlsG1AddSelect.X86Prepare
import Proofs.BlsG1Add.X86StandardOutput
import Proofs.BlsG1Add.ARMInfinityValue

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode chosen_point)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp12Conjugate (slice slices_disjoint slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsG1Add (project polynomial select_matches_reference map_select)
open Crypto.BlsG1Add.Standard.X86_64 hiding Invocation scopeAt family selector_replay Ready firstPoint secondPoint
  selector_value
open EthLib.Cryptography.Bls (G1 Fp)

def firstPoint (s : Cpu) := readPoint (byteView s.mem) (layout s).first
def secondPoint (s : Cpu) := readPoint (byteView s.mem) (layout s).second

private theorem cell_agrees (a b : Mem) (p : Val) (same : a.read p = b.read p) :
    (byteView a).cells p = (byteView b).cells p := by
  simp only [byteView,Arm64.Memory.ofFn,same]

private theorem selector_values {base : Val} (c : Invocation base) (ready : Ready c (readyLoop c.cpu)) :
    let start := selectorEntered c.cpu
    let last := readyLoop c.cpu
    let candidate := choice (Probe.firstZero.answer start) (Probe.secondZero.answer start)
      (Probe.sameU.answer start) (Probe.sameS.answer start)
    pointValue (selectionMemory last candidate 18) (layout c.cpu).out =
      (reference (firstPoint c.cpu) (secondPoint c.cpu)).1 ∧
    pointValue (byteView last.mem) (layout c.cpu).work =
      (reference (firstPoint c.cpu) (secondPoint c.cpu)).2 := by
  let s := c.cpu
  let u := readyLoop s
  let start := selectorEntered s
  let l := layout s
  let p := decode (firstPoint s)
  let q := decode (secondPoint s)
  have entryWork (addr : Val) (hit : l.workspace.Contains addr) : ¬(selectorSaved s).Contains addr :=
    fun saved => c.stackWork addr ⟨saved_inside c addr saved,hit⟩
  have entryInput (side : Bool) (addr : Val) (hit : (pointRegion (l.input side)).Contains addr) :
      ¬(selectorSaved s).Contains addr :=
    fun saved => c.stackInput side addr ⟨saved_inside c addr saved,hit⟩
  have input (a : Cpu) (side : Bool)
      (frame : ∀ addr, (pointRegion (l.input side)).Contains addr → a.mem.read addr = s.mem.read addr) :
      pointValue (byteView a.mem) (l.input side) = coordinates (decode (readPoint (byteView s.mem) (l.input side))) :=
    (point_agrees _ _ _ (c.resources.inputs side) (fun addr h => cell_agrees _ _ _ (frame addr h))).trans
      (point_coordinates c.workspace side)
  have selectedInput (side : Bool) :
      pointValue (byteView u.mem) (l.input side) = coordinates (decode (readPoint (byteView s.mem) (l.input side))) := by
    apply input
    intro addr hit
    exact ready.frame addr (fun work => c.resources.workInput side addr ⟨infinity_inside c.resources addr work,hit⟩)
      (entryInput side addr hit)
  have same (off : Nat) (later : 144 ≤ off) (fits : off+144 ≤ 720) :
      pointValue (byteView u.mem) (l.work+BitVec.ofNat 64 off) =
        pointValue (byteView s.mem) (l.work+BitVec.ofNat 64 off) := by
    apply point_agrees _ _ _ (copy_point_valid c.resources off fits)
    intro addr hit
    apply cell_agrees
    exact ready.frame addr (fun h => slices_disjoint l.workspace 0 144 off 144 c.resources.workspace
      later fits (by decide) (by decide) addr ⟨by simpa [Layout.workspace,slice,pointRegion] using h,hit⟩)
      (entryWork addr (copy_point_inside c.resources off fits addr hit))
  have first : pointValue (byteView u.mem) (Candidate.first.address u) = coordinates p := by
    change pointValue (byteView u.mem) (u.regs.get .rbx) = _
    rw [ready.ptr.first]
    exact selectedInput false
  have second : pointValue (byteView u.mem) (Candidate.second.address u) = coordinates q := by
    change pointValue (byteView u.mem) (u.regs.get .rbp) = _
    rw [ready.ptr.second]
    exact selectedInput true
  have generic : pointValue (byteView u.mem) (Candidate.general.address u) = coordinates (polynomial p q) := by
    change pointValue (byteView u.mem) (u.regs.get .r13+576#64) = _
    rw [ready.ptr.work]
    exact (same 576 (by decide) (by decide)).trans c.workspace.generic
  have doubled : pointValue (byteView u.mem) (Candidate.doubled.address u) = coordinates p.double := by
    change pointValue (byteView u.mem) (u.regs.get .r13+288#64) = _
    rw [ready.ptr.work]
    exact (same 288 (by decide) (by decide)).trans c.workspace.doubled
  have zeroValue : pointValue (byteView u.mem) l.work = coordinates (G1.zero : G1 Fp) := by
    have truth := infinity_value (probes start) u (pool base).base l.work (infinity_valid c.resources) ready.state.memory
    have one : (readWords (byteView start.mem) (pool base).base).value = 2^384 % modulus := by
      apply Eq.trans _ c.one
      apply congrArg Words.value
      apply read_field_agree _ c.poolValid
      intro addr hit
      apply cell_agrees
      exact entry_outside c addr (fun saved => c.stackPool addr ⟨saved_inside c addr saved,hit⟩)
    rw [truth,ready.probes.memory,one]
    exact Crypto.BlsG1Add.ARM64.infinity_coordinates
  have zero : pointValue (byteView u.mem) (Candidate.infinity.address u) = coordinates (G1.zero : G1 Fp) := by
    change pointValue (byteView u.mem) (u.regs.get .r13) = _
    rw [ready.ptr.work]
    exact zeroValue
  have fi : Probe.firstZero.answer start = (fromFp p.z == 0) := by
    have xy := input start false (fun addr hit => entry_outside c addr (entryInput false addr hit))
    change (fieldValue (byteView start.mem) (start.regs.get .rbx+96#64) == 0) = _
    rw [ready.start.first]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) xy)
  have si : Probe.secondZero.answer start = (fromFp q.z == 0) := by
    have xy := input start true (fun addr hit => entry_outside c addr (entryInput true addr hit))
    change (fieldValue (byteView start.mem) (start.regs.get .rbp+96#64) == 0) = _
    rw [ready.start.second]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) xy)
  have savedWork (off : Nat) (fits : off+48 ≤ 720) :
      fieldValue (byteView start.mem) (l.work+BitVec.ofNat 64 off) =
        fieldValue (byteView s.mem) (l.work+BitVec.ofNat 64 off) := by
    apply congrArg Words.value
    apply read_field_agree _ (slice_valid l.workspace off 48 c.resources.workspace fits (by decide))
    intro addr hit
    apply cell_agrees
    exact entry_outside c addr (entryWork addr (slice_inside l.workspace off 48 c.resources.workspace fits (by decide) addr hit))
  have su : Probe.sameU.answer start = (fromFp (project p q).u1 == fromFp (project p q).u2) := by
    change (fieldValue (byteView start.mem) (start.regs.get .r13+96#64) ==
        fieldValue (byteView start.mem) (start.regs.get .r13+144#64)) = _
    rw [ready.start.work]
    exact congrArg₂ (fun x y : Nat => x == y) ((savedWork 96 (by decide)).trans c.workspace.u1)
      ((savedWork 144 (by decide)).trans c.workspace.u2)
  have sv : Probe.sameS.answer start = (fromFp (project p q).s1 == fromFp (project p q).s2) := by
    change (fieldValue (byteView start.mem) (start.regs.get .r13+192#64) ==
        fieldValue (byteView start.mem) (start.regs.get .r13+240#64)) = _
    rw [ready.start.work]
    exact congrArg₂ (fun x y : Nat => x == y) ((savedWork 192 (by decide)).trans c.workspace.s1)
      ((savedWork 240 (by decide)).trans c.workspace.s2)
  refine ⟨?_,zeroValue⟩
  change pointValue (selectionMemory u _ 18) l.out = BlsG1Add.reference (firstPoint s) (secondPoint s)
  rw [BlsG1Add.reference,select_matches_reference,← ready.ptr.output]
  have result (k : Candidate) :
      pointValue (selectionMemory u k 18) (u.regs.get .r12) = pointValue (byteView u.mem) (k.address u) :=
    chosen_point (byteView u.mem) (u.regs.get .r12) (k.address u) 0#64 true
  rw [result]
  unfold choice
  rw [map_select (fun k : Candidate => pointValue (byteView u.mem) (k.address u)),
    first,second,generic,doubled,zero,fi,si,su,sv]

structure SerialResult (s t : Cpu) : Prop where
  value : pointValue (byteView t.mem) (layout s).out = (reference (firstPoint s) (secondPoint s)).1
  infinity : pointValue (byteView t.mem) (layout s).work = (reference (firstPoint s) (secondPoint s)).2
  ret : t.rip = s.mem.readSize .q (link s).base
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : t.regs.get .rax = 0#64
  live : t.ms = none
  frame : ∀ p, ¬(pointRegion (layout s).out).Contains p → ¬(layout s).infinity.Contains p →
    ¬(Crypto.BlsG1AddSelect.X86_64.stack s).Contains p → t.mem.read p = s.mem.read p

theorem serial {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (selectorTrace c.cpu) (selectorOut c.cpu) ∧
      BeforeReturn c ∧ SerialResult c.cpu (selectorOut c.cpu) := by
  obtain ⟨head,ready⟩ := prepare c
  let s := c.cpu
  let t := selectedState s
  let u := readyLoop s
  have afterFill (p : Val) (noOut : ¬(pointRegion (layout s).out).Contains p) :
      t.mem.read p = u.mem.read p := by
    rw [← byteView_read,ready.result.memory,selectionMemory,ready.ready.ptr.output]
    exact (read8_of_cell p (writeWords_outside _ _ _ _ p
      (caller_outside_delta _ c.resources.out p noOut))).trans (byteView_read _ p)
  have saved (p : Val) (hit : (selectorSaved s).Contains p) : t.mem.read p = (pushedMemory s 6).read p := by
    have apart (p : Val) (inside : (layout s).workspace.Contains p) : ¬(selectorSaved s).Contains p :=
      fun scratch => c.stackWork p ⟨saved_inside c p scratch,inside⟩
    have different : ¬(layout s).infinity.Contains p := fun h => apart p (infinity_inside c.resources p h) hit
    rw [afterFill p (fun h => apart p (c.resources.out_inside p h) hit),ready.ready.state.frame p different,
      ready.ready.probes.memory,(selector_entry s c.live).memory]
  have label : t.mem.readSize .q (link s).base = s.mem.readSize .q (link s).base := by
    apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
    intro i
    have there := caller_region_contains_offset _ c.linkValid i.val i.isLt
    rw [afterFill _ (fun h => c.outLink _ ⟨h,there⟩)]
    exact ready.ready.frame _ (fun h => c.workLink _ ⟨infinity_inside c.resources _ h,there⟩)
      (fun h => c.stackLink _ ⟨saved_inside c _ h,there⟩)
  have grant : DataGrants c.authority selectorRelease t := by
    apply selector_return_data _ _ ready.result.live
    intro i bounds
    have stackKnown : t.regs.get .rsp = s.regs.get .rsp-56#64 := ready.stack
    have addr (h : i < 48) : t.regs.get .rsp+8#64+BitVec.ofNat 64 i =
        (stack s).base+BitVec.ofNat 64 (8+i) := by
      rw [stackKnown,stack,BitVec.ofNat_add]
      bv_omega
    by_cases early : i < 48
    · rw [addr early]
      exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 56; omega))
    · have eq : t.regs.get .rsp+8#64+BitVec.ofNat 64 i = (link s).base+BitVec.ofNat 64 (i-48) := by
        rw [stackKnown,link]
        have k : i = 48+(i-48) := by omega
        have sum := congrArg (BitVec.ofNat 64) k
        simp only [BitVec.ofNat_add] at sum
        rw [sum]
        bv_omega
      rw [eq]
      exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change _ < 8; omega))
  have done := selector_exit_effect s t ready.result.live ready.stack
    (by rw [show s.regs.get .rsp = (link s).base from rfl,label]; exact c.returnCanonical)
    label (saved_valid c) saved
  obtain ⟨_,exit,_,rfl⟩ := selector_replay selector_release_code ready.pc
    (head.keeps_code c.codeRights c.image) c.codeRights grant done.live
  have values := selector_values c ready.ready
  refine ⟨head.append exit,ready,⟨?_,?_,done.pc,done.stack,done.saved,done.status,done.live,?_⟩⟩
  · change pointValue (byteView (execute selectorRelease t).mem) (layout s).out = _
    rw [done.memory,ready.result.memory]
    exact values.1
  · change pointValue (byteView (execute selectorRelease t).mem) (layout s).work = _
    rw [done.memory]
    exact (point_agrees _ _ _ (infinity_valid c.resources) (fun p hit => cell_agrees _ _ _
      (afterFill p (fun out => c.resources.out_infinity p ⟨out,hit⟩)))).trans values.2
  · intro p noOut noScratch noStack
    change (execute selectorRelease t).mem.read p = _
    rw [done.memory,afterFill p noOut]
    exact ready.ready.frame p noScratch (fun h => noStack (saved_inside c p h))

end Crypto.BlsG1AddSelect.X86_64
