import Proofs.BlsG1InSubgroup.X86FieldRetirement

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Double (Operation)

set_option maxRecDepth 16000

private theorem field_saved {adx : Bool} {base : Val} {site : Fin 10} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (fieldSetupOffset site)) (live : s.ms = none)
    (target : canonical (fieldBase base site) = true) (i : Fin 6) :
    (fieldEntry adx site s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  obtain ⟨_,_,_,_,callPC,active,_⟩ := field_arguments adx site base s live pc
  unfold fieldEntry
  rw [call_effect adx (fieldCallSite site) base _ callPC active (by rwa [field_target])]
  change ((execute (fieldSetup site) s).regs.set .rsp _).get (savedReg i) = _
  have away : ∀ j : Fin 6, savedReg j ≠ .rsp ∧ .rdi ≠ savedReg j ∧ .rsi ≠ savedReg j ∧ .rdx ≠ savedReg j :=
    by decide +kernel
  rw [Regs.get_set_ne _ _ _ _ (away i).1.symm]
  let a := (fieldOperands site).1
  let b := (fieldOperands site).2.1
  let d := (fieldOperands site).2.2
  let first := step (a.instruction .rdi) s
  let second := step (b.instruction .rsi) first
  have la : first.ms = none := (a.metadata .rdi s live).1
  have lb : second.ms = none := (b.metadata .rsi first la).1
  change (step (d.instruction .rdx) second).regs.get (savedReg i) = _
  exact (d.keeps .rdx _ second lb (away i).2.2.2).trans
    ((b.keeps .rsi _ first la (away i).2.2.1).trans (a.keeps .rdi _ s live (away i).2.1))

theorem FieldEntry.outside_link {adx : Bool} {base : Val} {site : Fin 10} {s child : Cpu}
    (entry : FieldEntry adx site base s child) (valid : (fieldLink child).Valid)
    (p : Val) (away : ¬(fieldLink child).Contains p) : (byteView child.mem).cells p = (byteView s.mem).cells p := by
  rw [entry.memory,byteView_write64]
  apply write64_cells_outside
  have out := caller_outside_delta _ valid p away
  change 8 ≤ (p - child.regs.get .rsp).toNat at out
  rwa [entry.stack] at out

theorem FieldPlacement.link_inside {a : Authority} {s : Cpu} (placement : FieldPlacement a s)
    (p : Val) (inside : (fieldLink s).Contains p) : (fieldSpill s).Contains p := by
  have pos : fieldLink s = slice (fieldSpill s) 56 8 := by
    simp only [fieldLink, fieldSpill, slice]
    congr 1
    bv_omega
  exact slice_inside _ _ _ placement.spillValid (by change 56+8 ≤ 64; decide) (by decide) p (pos ▸ inside)

structure WrapperFieldEffect {adx : Bool} {base : Val} (c : Invocation adx base)
    (site : Fin 10) (operation : Operation) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (callOffset adx (fieldCallSite site)) + 5#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : fieldValue (byteView t.mem) ((fieldOperands site).2.2.value base s) =
    operation.residue (fieldValue (byteView s.mem) ((fieldOperands site).1.value base s))
      (fieldValue (byteView s.mem) ((fieldOperands site).2.1.value base s))
  frame : ∀ p, ¬(fieldSpill (fieldEntry adx site s)).Contains p →
    ¬((fieldOperands site).2.2.region base s).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p

theorem wrapper_field_effect {adx : Bool} {base : Val} {c : Invocation adx base} {site : Fin 10}
    {s t : Cpu} {op : Operation} (stage : AtField c site s)
    (entry : FieldEntry adx site base s (fieldEntry adx site s))
    (placement : FieldPlacement c.clipped (fieldEntry adx site s))
    (child : FieldRetirement op (fieldEntry adx site s) t) :
    WrapperFieldEffect c site op s t := by
  let u := fieldEntry adx site s
  have prior (p : Val) (outside : ¬(fieldSpill u).Contains p) :
      (byteView u.mem).cells p = (byteView s.mem).cells p :=
    entry.outside_link placement.linkValid p (fun hit => outside (placement.link_inside p hit))
  have preserved (p : Val) (valid : (fieldRegion p).Valid)
      (away : (fieldSpill u).Disjoint (fieldRegion p)) :
      fieldValue (byteView u.mem) p = fieldValue (byteView s.mem) p := by
    unfold fieldValue
    rw [read_field_agree _ valid (fun a hit => prior a (fun touch => away a ⟨touch,hit⟩))]
  refine ⟨child.pc.trans entry.link,child.live,?_,?_,?_,?_⟩
  · rw [child.stack,entry.stack]
    bv_omega
  · intro i
    exact (child.saved i).trans (field_saved stage.pc stage.live (c.field_pc site) i)
  · have left := preserved (u.regs.get .rdi) placement.leftValid placement.leftApart
    have right := preserved (u.regs.get .rsi) placement.rightValid placement.rightApart
    have value := child.value
    rw [left,right,entry.left,entry.right,entry.result] at value
    exact value
  · intro p noSpill noOutput
    have disjoint : ¬(outField u).Contains p := by
      change ¬(outField (fieldEntry adx site s)).Contains p
      simpa only [outField,FieldAddress.region,entry.result] using noOutput
    exact (child.frame p noSpill disjoint).trans (prior p noSpill)

#print axioms wrapper_field_effect

end Crypto.BlsG1InSubgroup.X86_64
