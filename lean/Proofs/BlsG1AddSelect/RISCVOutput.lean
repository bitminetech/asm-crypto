import Proofs.BlsG1AddSelect.RISCVEntry
import Proofs.BlsG1Add.RISCVStandardSelectorTrace
import Proofs.BlsG1Add.RISCVStandardOutput
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk observations)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsG1Add (riscvSelectInstructions select_matches_reference map_select project polynomial)
open Crypto.BlsG1Add.Standard.RISCV64 hiding Invocation layout scopeAt Path Ready SelectorResult loop_path selector_ret_path
  prepare_selector firstPoint secondPoint selector_value
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp12Conjugate (slice slices_disjoint)
open Crypto.P256.ModAdd.RISCV64.Linked (fetch decoded_bytes fetch_instruction)
open EthLib.Cryptography.Bls (G1 Fp)

attribute [local irreducible] execute readyLoop selectLoop selectionMemory

def bodyFirstPoint (s : CPU) := readPoint s.mem (bodyLayout s).first
def bodySecondPoint (s : CPU) := readPoint s.mem (bodyLayout s).second

private theorem selector_value {base : Addr} (c : BodyInvocation base)
    (ready : Ready c (readyLoop c.cpu)) :
    pointValue (selectionMemory (readyLoop c.cpu)
      (choice (Probe.firstZero.answer c.cpu) (Probe.secondZero.answer c.cpu) (Probe.sameU.answer c.cpu)
        (Probe.sameS.answer c.cpu)) 18) (bodyLayout c.cpu).out =
      (reference (bodyFirstPoint c.cpu) (bodySecondPoint c.cpu)).1 := by
  let s := c.cpu
  let u := readyLoop s
  let l := bodyLayout s
  let p := decode (bodyFirstPoint s)
  let q := decode (bodySecondPoint s)
  have original (side : Bool) :
      pointValue u.mem (l.input side) = pointValue s.mem (l.input side) := by
    apply point_agrees _ _ _ (c.resources.inputs side)
    intro x hit
    apply ready.frame
    exact fun changed => c.resources.workInput side x ⟨infinity_inside c.resources x changed,hit⟩
  have same (off : Nat) (later : 144 ≤ off) (fits : off+144 ≤ 720) :
      pointValue u.mem (l.work+BitVec.ofNat 64 off) = pointValue s.mem (l.work+BitVec.ofNat 64 off) := by
    apply point_agrees _ _ _ (copy_point_valid c.resources off fits)
    intro x hit
    apply ready.frame
    intro changed
    have head : (slice l.workspace 0 144).Contains x := by
      simpa [Layout.workspace,Layout.infinity,pointRegion,slice] using changed
    exact slices_disjoint _ 0 144 off 144 c.resources.workspace later fits (by decide) (by decide) x ⟨head,hit⟩
  have left : pointValue u.mem (Candidate.first.address u) = coordinates p := by
    change pointValue u.mem (u.reg 10#5) = _
    rw [ready.first]
    exact (original false).trans (point_coordinates c.workspace false)
  have right : pointValue u.mem (Candidate.second.address u) = coordinates q := by
    change pointValue u.mem (u.reg 11#5) = _
    rw [ready.second]
    exact (original true).trans (point_coordinates c.workspace true)
  have general : pointValue u.mem (Candidate.general.address u) = coordinates (polynomial p q) := by
    change pointValue u.mem (u.reg 29#5+576#64) = _
    rw [ready.work]
    exact (same 576 (by decide) (by decide)).trans c.workspace.generic
  have dbl : pointValue u.mem (Candidate.doubled.address u) = coordinates p.double := by
    change pointValue u.mem (u.reg 29#5+288#64) = _
    rw [ready.work]
    exact (same 288 (by decide) (by decide)).trans c.workspace.doubled
  have zero : pointValue u.mem (Candidate.infinity.address u) = coordinates (G1.zero : G1 Fp) := by
    change pointValue u.mem (u.reg 29#5) = _
    rw [ready.work]
    exact ready.infinity
  have fi : Probe.firstZero.answer s = (fromFp p.z == 0) :=
    congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) (point_coordinates c.workspace false))
  have si : Probe.secondZero.answer s = (fromFp q.z == 0) :=
    congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) (point_coordinates c.workspace true))
  have su : Probe.sameU.answer s = (fromFp (project p q).u1 == fromFp (project p q).u2) :=
    congrArg₂ (fun x y : Nat => x == y) c.workspace.u1 c.workspace.u2
  have sv : Probe.sameS.answer s = (fromFp (project p q).s1 == fromFp (project p q).s2) :=
    congrArg₂ (fun x y : Nat => x == y) c.workspace.s1 c.workspace.s2
  change pointValue (selectionMemory u _ 18) l.out = BlsG1Add.reference (bodyFirstPoint s) (bodySecondPoint s)
  rw [BlsG1Add.reference,select_matches_reference,← ready.output]
  have result (k : Candidate) : pointValue (selectionMemory u k 18) (u.reg 12#5) =
      pointValue u.mem (k.address u) := by
    unfold selectionMemory
    exact BlsG1Double.chosen_point u.mem (u.reg 12#5) (k.address u) 0#64 true
  rw [result]
  unfold choice
  rw [map_select (fun k : Candidate => pointValue u.mem (k.address u)),left,right,general,dbl,zero,fi,si,su,sv]

def protectedRegs : List Reg := [1,2,3,4,8,9,18,19,20,21,22,23,24,25,26,27]

def protectedInt (r : Reg) : Prop := r ∈ protectedRegs

private def abiByte (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).any (fun op => protectedRegs.all (fun r => decide (op.registerTarget ≠ some r)))

private theorem abi_image : riscvSelectInstructions.all abiByte = true := by decide +kernel

private theorem register_target {base : Addr} {s : CPU} {op : Op}
    (placed : Placement base s) (seen : fetch riscvSelectInstructions base s = some op)
    (r : Reg) (saved : protectedInt r) : op.registerTarget ≠ some r := by
  obtain ⟨item⟩ := decoded_bytes (fetch_instruction placed.image seen)
  have member : item.bytes ∈ riscvSelectInstructions :=
    (congrArg (fun ls => item.bytes ∈ ls) item.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have safe := List.all_eq_true.mp abi_image _ member
  unfold abiByte at safe
  rw [item.decoded] at safe
  exact of_decide_eq_true (List.all_eq_true.mp safe r saved)

theorem Path.saved {base : Addr} {s t : CPU} {e : List (List Access)} (walk : Path base s e t)
    (placed : Placement base s) (r : Reg) (saved : protectedInt r) : t.reg r = s.reg r := by
  induction walk with
  | nil => rfl
  | @step cur _ op _ site grants _ ih =>
    have one : Path base cur [op.accesses cur] (op.step cur) := .step site grants (.nil _)
    exact (ih (one.keeps_placed placed)).trans (op.keeps_register _ _ (register_target placed site r saved))

structure BodyResult (s t : CPU) : Prop where
  value : pointValue t.mem (bodyLayout s).out = (reference (bodyFirstPoint s) (bodySecondPoint s)).1
  infinity : pointValue t.mem (bodyLayout s).work = (reference (bodyFirstPoint s) (bodySecondPoint s)).2
  ret : t.pc = s.reg 1
  status : t.reg 10#5 = 0#64
  saved : ∀ r, protectedInt r → t.reg r = s.reg r
  frame : ∀ p, ¬(pointRegion (bodyLayout s).out).Contains p → ¬(bodyLayout s).infinity.Contains p → t.mem.cells p = s.mem.cells p

theorem body_serial {base : Addr} (c : BodyInvocation base) :
    Path base c.cpu (selectTrace c.cpu) (selectorOut c.cpu) ∧ BodyResult c.cpu (selectorOut c.cpu) := by
  obtain ⟨head,ready⟩ := prepare_selector c
  let s := c.cpu
  let start := readyLoop s
  let done := selectLoop start 18
  have looped := selection_loop start ready.rights ready.counter ready.mask 18 (by decide)
  have copied := loop_path (head.keeps_placed c.placement) ready.pc ready.rights ready.counter ready.mask 18 (by decide)
  have before := head.append copied
  have atRet : done.pc = base+294#64 := by rw [looped.pc,if_pos rfl,ready.pc,BitVec.add_assoc]; rfl
  have ret := selector_ret_path (before.keeps_placed c.placement) atRet
  have walk : Path base s (selectTrace s) (selectorOut s) := before.append ret
  have retEffect := execute_ret done
  have memory : (selectorOut s).mem = done.mem := by
    change (execute selectorReturn done).mem = done.mem
    rw [retEffect]
    rfl
  have actualLink : (s.reg 1#5) &&& ~~~1#64 = s.reg 1#5 :=
    Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAlignment
  have retour : (selectorOut s).pc = s.reg 1 := by
    rw [selectorOut,retEffect]
    change done.reg 1#5 &&& ~~~1#64 = s.reg 1#5
    have linkHeld : done.reg 1#5 = start.reg 1#5 := (loop_abi start 18).1
    rw [linkHeld,ready.link,actualLink]
  have status : (selectorOut s).reg 10#5 = 0#64 := by
    rw [selectorOut,retEffect]
    change (done.put 10#5 0#64).reg 10#5 = 0#64
    simp [Crypto.RISCV64.reg_put]
  refine ⟨walk,⟨?_,?_,retour,status,walk.saved c.placement,?_⟩⟩
  · rw [memory,looped.memory]
    exact selector_value c ready
  · have copies (p : Addr) (hit : (bodyLayout s).infinity.Contains p) : done.mem.cells p = start.mem.cells p := by
      rw [looped.memory]
      unfold selectionMemory
      exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ p
        (Crypto.ARM64.Imported.caller_outside_delta _ ready.rights.outputValid p (fun inside =>
          c.resources.out_infinity p ⟨ready.output ▸ inside,hit⟩))
    rw [memory]
    exact (point_agrees _ _ _ (infinity_valid c.resources) copies).trans ready.infinity
  · intro p noOut noScratch
    rw [memory,looped.memory]
    unfold selectionMemory
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ p
      (Crypto.ARM64.Imported.caller_outside_delta _ ready.rights.outputValid p
        (fun wrote => noOut (ready.output ▸ wrote)))).trans (ready.frame p noScratch)

def firstPoint (s : CPU) := readPoint s.mem (layout s).first
def secondPoint (s : CPU) := readPoint s.mem (layout s).second

def trace (s : CPU) := observations (aesOps selectorEntryCode) s ++ selectTrace (selectorBody s)

structure SerialResult (s t : CPU) : Prop where
  value : pointValue t.mem (layout s).out = (reference (firstPoint s) (secondPoint s)).1
  infinity : pointValue t.mem (layout s).work = (reference (firstPoint s) (secondPoint s)).2
  ret : t.pc = s.reg 1
  status : t.reg 10#5 = 0#64
  saved : ∀ r, protectedInt r → t.reg r = s.reg r
  frame : ∀ p, ¬(pointRegion (layout s).out).Contains p → ¬(layout s).infinity.Contains p → t.mem.cells p = s.mem.cells p

theorem serial {base : Addr} (c : Invocation base) :
    Path base c.cpu (trace c.cpu) (selectorOut (selectorBody c.cpu)) ∧
      SerialResult c.cpu (selectorOut (selectorBody c.cpu)) := by
  have f := selector_entry c.cpu
  have before := selector_entry_path c.placement c.pc
  obtain ⟨body,known⟩ := body_serial c.body
  change Path base (selectorBody c.cpu) _ _ at body
  change BodyResult (selectorBody c.cpu) (selectorOut (selectorBody c.cpu)) at known
  have whole := before.append body
  have value := known.value
  have scratch := known.infinity
  have first : bodyFirstPoint (selectorBody c.cpu) = firstPoint c.cpu := by
    unfold bodyFirstPoint firstPoint
    rw [body_layout,f.memory]
  have second : bodySecondPoint (selectorBody c.cpu) = secondPoint c.cpu := by
    unfold bodySecondPoint secondPoint
    rw [body_layout,f.memory]
  rw [body_layout,first,second] at value scratch
  refine ⟨whole,⟨value,scratch,known.ret.trans f.link,known.status,whole.saved c.placement,?_⟩⟩
  intro p noOut noScratch
  have fact := known.frame p
  rw [body_layout,f.memory] at fact
  exact fact noOut noScratch

end Crypto.BlsG1AddSelect.RISCV64
