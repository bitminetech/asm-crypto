import Proofs.BlsG1InSubgroup.X86FieldPlan

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

def sameX (p q : G1 Fp) : Bool := FieldOps.beq ((p.x * G1.beta) * (q.z * q.z)) (q.x * (p.z * p.z))

def xGate (p q : G1 Fp) : Bool := (!q.isInfinity) && sameX p q

def xStage (s : Cpu) : Cpu := execute compareMarkers (execute compareCode s)

def xEvents (s : Cpu) : List Event :=
  wrapperEvents compareCode s ++ wrapperEvents compareMarkers (execute compareCode s)

set_option maxRecDepth 16000

attribute [local irreducible] execute

theorem x_replay {adx : Bool} {base : Val} {c : Invocation adx base} {s : Cpu} {events : List Event}
    (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s)
    (pos : FieldPosition c s (!(multipliedPoint (initialPoint c)).isInfinity))
    (pc : s.rip = base + 301#64) (image : FieldImage c)
    (values : Realizes base s (afterField (initialPoint c) (multipliedPoint (initialPoint c)) 5)) :
    LinkedReplay (linkedFamily adx base) c.clipped s (xEvents s) (xStage s) ∧
      (xStage s).rip = base + 430#64 ∧
      FieldPosition c (xStage s) (xGate (initialPoint c) (multipliedPoint (initialPoint c))) ∧
      Realizes base (xStage s) (afterField (initialPoint c) (multipliedPoint (initialPoint c)) 5) := by
  let p := initialPoint c
  let q := multipliedPoint p
  have allow (o : Val) (fit : o.toNat + 48 ≤ 392) :
      ∀ j < 48, canonical (s.regs.get .rsp + o + BitVec.ofNat 64 j) = true ∧
        c.clipped.readable (s.regs.get .rsp + o + BitVec.ofNat 64 j) := by
    obtain ⟨valid,read,_⟩ := (FieldAddress.stack o 8).window_resources c pos.stack pos.point image.beta fit
    intro j fits
    exact read _ (caller_region_contains_offset _ valid j fits)
  let mid := execute compareCode s
  have scan := compare_effect s pos.live
  obtain ⟨_,path,_,seen⟩ := wrapper_replay (checked_compare adx) pc
    (c.image_after prefixRun .wrapper) (c.code_rights .wrapper)
    (wrapper_data_of_grants (compare_data s c.clipped pos.live (allow 288 (by decide)) (allow 240 (by decide)))) scan.live
  rw [seen] at path
  have first := lift_wrapper path
  have cursor : mid.rip = base + BitVec.ofNat 64 421 := by
    change (execute compareCode s).rip = _
    rw [scan.pc,pc]
    change base + 301#64 + 120#64 = base + 421#64
    bv_omega
  have metadata := compare_marker_frame mid scan.live
  obtain ⟨_,marks,_,markSeen⟩ := wrapper_replay (checked_markers adx).2.2 cursor
    (c.image_after (prefixRun.append first) .wrapper) (c.code_rights .wrapper)
    (marker_data _ _).2.2 metadata.2.1
  rw [markSeen] at marks
  have left := values (.stack 288 8) (by simp [FieldAddress.aligned,FieldAddress.fixedWindow]) _ (x_values_computed p q).1
  have right := values (.stack 240 8) (by simp [FieldAddress.aligned,FieldAddress.fixedWindow]) _ (x_values_computed p q).2
  let l := readWords (byteView s.mem) (s.regs.get .rsp + 288#64)
  let r := readWords (byteView s.mem) (s.regs.get .rsp + 240#64)
  have a : l.value = Crypto.BlsFp6Mul.fromFp ((p.x * G1.beta) * (q.z * q.z)) := left
  have b : r.value = Crypto.BlsFp6Mul.fromFp (q.x * (p.z * p.z)) := right
  have decision : (mid.regs.get .rax == 0#64) = sameX p q := by
    have eq := Crypto.BlsG1Add.equality_reduce l r
    change ((Crypto.BlsG1Add.xorWords l r).orReduce == 0#64) = _ at eq
    change ((execute compareCode s).regs.get .rax == 0#64) = _
    rw [scan.reduced]
    exact eq.trans (by simpa only [beq_iff_eq] using encoded_words_equal l r _ _ a b)
  have reg (r : GPR) (h1 : r ≠ .rax) (h2 : r ≠ .rcx) (h3 : r ≠ .rdx) (h4 : r ≠ .r8) (h5 : r ≠ .r13) :
      (xStage s).regs.get r = s.regs.get r :=
    (metadata.2.2.2 r h1 h5).trans (scan.saved r h1 h2 h3 h4)
  have stack := reg .rsp (by decide) (by decide) (by decide) (by decide) (by decide)
  have point := reg .rbx (by decide) (by decide) (by decide) (by decide) (by decide)
  have dest := reg .rbp (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨first.append (lift_wrapper marks),?_,⟨metadata.2.1,stack.trans pos.stack,point.trans pos.point,
    dest.trans pos.destination,?_,?_,pos.savedArea.same_memory (metadata.1.trans scan.memory)⟩,?_⟩
  · change (execute compareMarkers mid).rip = _
    rw [metadata.2.2.1,cursor]
    change base + 421#64 + 9#64 = base + 430#64
    bv_omega
  · exact (congrArg (Value.trunc .b) (reg .r12 (by decide) (by decide) (by decide) (by decide) (by decide))).trans pos.inputInf
  · have flag : mid.getReg .b .r13 = boolWord (!q.isInfinity) :=
      (congrArg (Value.trunc .b) (scan.saved .r13 (by decide) (by decide) (by decide) (by decide))).trans pos.gating
    change (execute compareMarkers mid).getReg .b .r13 = _
    rw [compare_marker mid scan.live _ flag,decision]
    rfl
  · have same : (xStage s).mem = s.mem := metadata.1.trans scan.memory
    intro o fit val recognized
    have location : o.value base (xStage s) = o.value base s := by
      cases o <;> simp only [FieldAddress.value,stack,point]
    rw [same,location]
    exact values o fit val recognized

theorem x_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : xEvents s = xEvents t := by
  have a := compare_effect s ls
  have b := compare_effect t lt
  have pos : (execute compareCode s).rip = (execute compareCode t).rip := by rw [a.pc,b.pc,pc]
  unfold xEvents
  rw [compare_public_events pc stack ls lt,(markers_public pos a.live b.live).2.2]

#print axioms x_replay
#print axioms x_public

end Crypto.BlsG1InSubgroup.X86_64
