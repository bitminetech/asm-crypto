import Proofs.BlsG2Decode.X86Walk
import Proofs.BlsG2Decode.X86Completion
import Proofs.BlsG2Decode.X86SubgroupLayout

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG2InSubgroup.X86_64 (Included)
open Crypto.BlsG2Uncompress.X86_64 (callerInput callerLink linkedCode linkedLiteral callerScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2InSubgroup.X86_64 (target image subgroupStatic scopeAt)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG2InSubgroup (Callee)

def wrapperRegion (adx : Bool) (base : Val) : Region := ⟨base, byteLength (bytes adx)⟩

def predicateBytes (adx : Bool) (addr p : Val) : Prop :=
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  (image addr).Contains p ∨
    ∃ (k : Callee) (t : Cpu), t.rip = target addr k ∧ subgroupStatic (target addr k) t p k

def scope (adx : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion adx base).Contains p ∨ (callerInput s).Contains p ∨ (callerLink s).Contains p ∨
    linkedCode adx (parserBase base) p ∨ (∃ t, linkedLiteral adx (parserBase base) t p) ∨
    predicateBytes adx (subgroupBase base) p
  exclusive p := (workStack s).Contains p ∨ (callerOutput s).Contains p

structure Boundary (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  wrapper : WrapperResources adx base rights s
  output : OutputStatic rights s
  codeValid : (wrapperRegion adx base).Valid
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  outputAligned : (s.regs.get .rsi).toNat % 8 = 0
  inputValid : (callerInput s).Valid
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  separate : ∀ p, (scope adx base s).exclusive p → ¬(scope adx base s).shared p
  permissions : ScopedAuthority (scope adx base s) rights

variable {adx : Bool} {base : Val} {rights : Authority} {s t u prior : Cpu} {e : List Event}

theorem Boundary.readonly (b : Boundary adx base rights s) (p : Val)
    (held : (scope adx base s).shared p) : ¬ rights.writable p :=
  fun w => b.separate p (b.permissions.write p w) held

theorem Boundary.walk (b : Boundary adx base rights s)
    (path : LinkedReplay (wrapperFamily adx base) rights t e u) :
    Walk adx base rights (scope adx base s) t e u :=
  Walk.wrapper ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ b.permissions
    (fun j fit => .inl (.inl (caller_region_contains_offset _ b.codeValid j fit))) path

theorem Boundary.loaded (b : Boundary adx base rights s)
    (same : ∀ p, (scope adx base s).shared p → t.mem.read p = s.mem.read p) :
    loaded (bytes adx) base t := by
  intro j fit
  change UInt8.ofBitVec (t.mem.read (base + BitVec.ofNat 64 j)) = _
  rw [same (base + BitVec.ofNat 64 j) (.inl (caller_region_contains_offset _ b.codeValid j fit))]
  exact b.wrapper.loaded j fit

theorem parser_exclusive (h : ParserEntered base s u) (valid : (workStack s).Valid)
    (p : Val) (held : (callerScope adx (parserBase base) u).exclusive p) :
    (workStack s).Contains p := by
  rcases held with work | point
  · apply Core.x86.inside _ valid .parser p
    change (callerFrame u).Contains p at work
    rw [parser_slice h.stack] at work
    exact work
  · apply Core.x86.inside _ valid .point p
    change (callerOutput u).Contains p at point
    rw [parser_slot h, point_slice] at point
    exact point

theorem parser_included (h : ParserEntered base s u) (valid : (workStack s).Valid) :
    Included (callerScope adx (parserBase base) u) (scope adx base s) := by
  have own p a := Or.inl (b := (callerOutput s).Contains p) (parser_exclusive (adx := adx) h valid p a)
  refine ⟨?_, own⟩
  intro p held
  rcases held with (input | link | code | literal) | owned
  · exact .inl (.inr (.inl (by simpa only [callerInput, h.input] using input)))
  · have eq : callerLink u = childLink s := by
      unfold callerLink
      rw [h.stack]
      exact congrArg (fun x => Region.mk x 8) (childLink_base s).symm
    rw [eq] at link
    exact .inr (.inl (Core.x86.inside _ valid .link p link))
  · exact .inl (.inr (.inr (.inr (.inl code))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨u, literal⟩)))))
  · exact .inr (own p owned)

theorem predicate_exclusive (h : SubgroupEntered base s prior u) (valid : (workStack s).Valid)
    (p : Val) (held : (@scopeAt ⟨adx⟩ (subgroupBase base) u).exclusive p) :
    (workStack s).Contains p := by
  rcases held with work | flag
  · exact Core.x86.inside _ valid .predicate p (subgroup_stack h ▸ (show (predicateStack u).Contains p from work))
  · rw [subgroup_flag h] at flag
    exact Core.x86.inside _ valid .flag p flag

theorem predicate_included (h : SubgroupEntered base s prior u) (valid : (workStack s).Valid) :
    Included (@scopeAt ⟨adx⟩ (subgroupBase base) u) (scope adx base s) := by
  refine ⟨?_, fun p a => .inl (predicate_exclusive (adx := adx) h valid p a)⟩
  intro p held
  rcases held with (code | tables | link | point) | owned
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl code))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr tables))))))
  · rw [subgroup_link_slot h] at link
    exact .inr (.inl (Core.x86.inside _ valid .link p link))
  · rw [subgroup_point h] at point
    exact .inr (.inl (Core.x86.inside _ valid .point p point))
  · exact .inr (.inl (predicate_exclusive (adx := adx) h valid p owned))

#print axioms Boundary.readonly
#print axioms Boundary.walk
#print axioms Boundary.loaded
#print axioms parser_exclusive
#print axioms parser_included
#print axioms predicate_exclusive
#print axioms predicate_included

end Crypto.BlsG2Decode.X86_64
