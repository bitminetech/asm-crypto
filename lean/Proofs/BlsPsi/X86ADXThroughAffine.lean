import Proofs.BlsPsi.X86ADXAffineAdmission

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def affineCall {base : Val} (c : Invocation base) := affine_invocation (affine_entry c)

theorem affine_public {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    Crypto.BlsG2Affine.X86_64.Public (affineCall c).cpu (affineCall d).cpu := by
  let a := affine_entry c
  let b := affine_entry d
  obtain ⟨_,sp,ptr,_⟩ := same
  have scratchSame : (affineScratch c.cpu).base = (affineScratch d.cpu).base := by
    rw [affine_scratch_shape,affine_scratch_shape]
    exact congrArg (· - 344#64) sp
  have slotSame : (callSlot c.cpu).base = (callSlot d.cpu).base := by
    rw [callSlot_start,callSlot_start,sp]
  exact ⟨a.input.trans (ptr.trans b.input.symm),a.output.trans (scratchSame.trans b.output.symm),
    a.stack.trans (slotSame.trans b.stack.symm),a.link.trans b.link.symm⟩

theorem affine_pair {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ s t events, events.length ≤ Crypto.BlsG2Affine.X86_64.instructionBound ∧
      Crypto.BlsG2Affine.X86_64.Path (affineCPU base c.cpu) (affineCall c).authority (affineCPU base c.cpu) events s ∧
      Crypto.BlsG2Affine.X86_64.Path (affineCPU base d.cpu) (affineCall d).authority (affineCPU base d.cpu) events t ∧
      Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s ∧
      Crypto.BlsG2Affine.X86_64.SerialResult (affineCall d) t :=
  Crypto.BlsG2Affine.X86_64.paired (affineCall c) (affineCall d) (affine_public c d same)

private theorem affine_scope_included {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) (p : Val) :
    (Crypto.BlsG2Affine.X86_64.scope s).protected p → (scope base c.cpu).protected p := by
  let g := affine_geometry e
  intro h
  rcases h with (⟨i,text⟩ | constant | link | input) | output | stack
  · exact .inl (.inl ⟨.affine i,affine_code_region e i ▸ text⟩)
  · exact .inl (.inr (.inl (affine_const_member e p constant)))
  · exact .inr (.inr (callSlot_inside c p (g.incoming ▸ link)))
  · exact .inl (.inr (.inr (.inr (g.input ▸ input))))
  · exact .inr (.inr (scratch_inside c p (g.output ▸ output)))
  · exact .inr (.inr (affine_spill_inside c p (g.frame ▸ stack)))

theorem affine_under_parent {base : Val} (c : Invocation base) :
    ScopedAuthority (scope base c.cpu) (affineCall c).authority := by
  have e := affine_entry c
  refine ⟨fun p h => affine_scope_included e p h.2, ?_,fun p h => affine_scope_included e p h.2⟩
  intro p h
  exact c.permissions.write p h.1

theorem affine_image_parent {base : Val} (c : Invocation base) :
    Crypto.BlsG2Affine.X86_64.ImageBorrow (affineCall c).cpu (scope base c.cpu) := by
  refine ⟨fun i j hj => ?_⟩
  have inside := (Crypto.BlsG2Affine.X86_64.imageBorrow (affineCall c)).code i j hj
  exact affine_scope_included (affine_entry c) _ inside

theorem schedule_affine {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority
      (affineCall c).cpu events s)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed (scope base c.cpu) c.cpu.mem.read m.read) :
    ∃ middle final,
      LinkedSchedule (wrapper base) c.authority env tick {c.cpu with mem := m} (affineTrace c.cpu)
        {(affineCall c).cpu with mem := middle} ∧
      Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env
        (tick+(affineTrace c.cpu).length) {(affineCall c).cpu with mem := middle} events {s with mem := final} ∧
      KeepsBorrowed (scope base c.cpu) s.mem.read final.read := by
  have text (i : Unit) (j : Nat) (hj : j < byteLength ((wrapper base).bytes i)) :
      (scope base c.cpu).protected ((wrapper base).address i+BitVec.ofNat 64 j) := by
    have h := caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j hj
    exact .inl (.inl ⟨.wrapper,h⟩)
  obtain ⟨middle,head,congr⟩ := (through_affine_setup c).scheduled env c.permissions text tick m agree
  obtain ⟨final,nested,related⟩ := path.scheduled env (affine_under_parent c) (affine_image_parent c)
    (tick+(affineTrace c.cpu).length) middle congr
  exact ⟨middle,final,head,nested,related⟩

end Crypto.BlsPsi.X86_64.ADX
