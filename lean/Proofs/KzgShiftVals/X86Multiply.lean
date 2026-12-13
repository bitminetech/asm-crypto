import Proofs.KzgShiftVals.X86Invoke

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (resultRegion leftRegion rightRegion scratchRegion observe)
open Crypto.Kzg.FrInverse.X86_64 (ProductAreas)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def Site.childResult (site : Site) (s : Cpu) : Cpu := productOutput (site.called s)

def Site.childEvents (site : Site) (s : Cpu) : List Event :=
  site.callEvents s ++ observe Crypto.Kzg.FrMul.X86_64.program (site.called s)

structure ChildEffect (site : Site) (base : Val) (spill link output : Region) (s t : Cpu) (a b : Fr) : Prop where
  inputs : Crypto.Kzg.FrMul.X86_64.Inputs (site.called s) (multiplyBase base)
  pc : t.rip = base + BitVec.ofNat 64 (site.offset + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  keep : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), t.regs.get r = s.regs.get r
  value : (readLimbs t.mem output.base).value = encodeValue (a * b)
  outputArea : resultRegion (site.called s) = output
  outputLeft : output.Disjoint (leftRegion (site.called s))
  outputRight : output.Disjoint (rightRegion (site.called s))
  memory : MemoryFrame s.mem t.mem
    (fun p => spill.Contains p ∨ link.Contains p ∨ output.Contains p)

theorem Site.multiply_child {base : Val} (site : Site) (c : Invocation base) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (sp : s.regs.get .rsp = (powerArea c.cpu).base)
    (wrapper : loaded x86Instructions base s)
    (image : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) s)
    (memory : MemoryFrame c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (outValid : (⟨site.dest s, 32⟩ : Region).Valid) (rightValid : (⟨site.right s, 32⟩ : Region).Valid)
    (stackApart : (innerStack c.cpu).Disjoint ⟨site.dest s, 32⟩)
    (rightApart : (innerStack c.cpu).Disjoint ⟨site.right s, 32⟩)
    (temporaryApartL : (temporaryArea c.cpu).Disjoint ⟨site.dest s, 32⟩)
    (temporaryApartR : (temporaryArea c.cpu).Disjoint ⟨site.right s, 32⟩)
    (allowedL : ∀ p, (⟨site.dest s, 32⟩ : Region).Contains p → (scope base c.cpu c.n).exclusive p)
    (allowedR : ∀ p, (⟨site.right s, 32⟩ : Region).Contains p → (scope base c.cpu c.n).protected p)
    (a b : Fr) (aValue : (readLimbs s.mem (site.dest s)).value = encodeValue a)
    (bValue : (readLimbs s.mem (site.right s)).value = encodeValue b) :
    LinkedReplay base c.authority s (site.childEvents s) (site.childResult s) ∧
      ChildEffect site base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) s (site.childResult s) a b := by
  let child := site.called s
  have target : canonical (multiplyBase base) = true := by
    have h := (c.multiplyCode.code 0 (by decide +kernel)).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have linkTarget := (c.code.code (site.offset + 5) (by cases site <;> decide +kernel)).1
  obtain ⟨width, args, _⟩ := site.arguments s live
  have entry := site.call_state pc live target
  have childSP : child.regs.get .rsp = (powerArea c.cpu).base - 8#64 := by
    change (site.called s).regs.get .rsp = _
    rw [entry, Regs.get_set_same, sp]
  have atPC : child.rip = multiplyBase base := by
    change (site.called s).rip = _
    rw [entry]
  have active : child.ms = none := by
    change (site.called s).ms = _
    rw [entry]
    exact args.live
  have outAddr : child.regs.get .rdx = (temporaryArea c.cpu).base := by
    change (site.called s).regs.get .rdx = _
    rw [entry, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx), args.destination, sp, temporary_base]
  have leftAddr : child.regs.get .rdi = site.dest s := by
    change (site.called s).regs.get .rdi = _
    rw [entry, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
    exact args.left
  have rightAddr : child.regs.get .rsi = site.right s := by
    change (site.called s).regs.get .rsi = _
    rw [entry, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
    exact args.right
  have childLink : child.mem.readSize .q (child.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
    change (site.called s).mem.readSize .q ((site.called s).regs.get .rsp) = _
    rw [entry, Regs.get_set_same]
    exact readSize_writeSize_q _ _ _
  have addrLink : (innerLink c.cpu).base = s.regs.get .rsp - 8#64 := by
    have address : (innerLink c.cpu).base = child.regs.get .rsp :=
      (congrArg Region.base (inner_link childSP)).symm
    exact address.trans (childSP.trans (congrArg (· - 8#64) sp.symm))
  have wroteLink : MemoryFrame s.mem child.mem (innerLink c.cpu).Contains := by
    have m : child.mem = s.mem.writeSize .q ((innerLink c.cpu).base) (base + BitVec.ofNat 64 (site.offset + 5)) := by
      change (site.called s).mem = _
      rw [entry, addrLink]
    rw [m]
    exact call_frame _ _ (area_valid c (by decide : 40 + 8 ≤ 168)) rfl _
  have stackValid := area_valid c (by decide : 0 + 48 ≤ 168)
  have spillValid := area_valid c (by decide : 0 + 40 ≤ 168)
  have liftRange (p : Val) :
      ((spillArea c.cpu).Contains p → (innerStack c.cpu).Contains p) ∧
      ((innerLink c.cpu).Contains p → (innerStack c.cpu).Contains p) := by
    refine ⟨?_, ?_⟩
    · intro h
      have shape : (innerStack c.cpu).base = (stackArea c.cpu).base := by
        simp [innerStack, Crypto.HMACSHA256.regionSlice]
      have spillShape : (spillArea c.cpu).base = (stackArea c.cpu).base := by
        simp [spillArea, Crypto.HMACSHA256.regionSlice]
      change (innerStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (innerStack c.cpu).base.toNat + 48
      change (spillArea c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (spillArea c.cpu).base.toNat + 40 at h
      rw [shape]
      rw [spillShape] at h
      exact ⟨h.1, by omega⟩
    · intro h
      have slice : Crypto.HMACSHA256.regionSlice (innerStack c.cpu) 40 8 = innerLink c.cpu := by
        simp [innerStack, innerLink, Crypto.HMACSHA256.regionSlice]
      exact Crypto.HMACSHA256.regionSlice_inside _ _ _ stackValid (by decide : 40 + 8 ≤ 48) p (slice.symm ▸ h)
  have outArea : resultRegion child = temporaryArea c.cpu := congrArg (fun p => (⟨p, 32⟩ : Region)) outAddr
  have leftArea : leftRegion child = ⟨site.dest s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) leftAddr
  have rightArea : rightRegion child = ⟨site.right s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) rightAddr
  have noLinkL (p : Val) (h : (⟨site.dest s, 32⟩ : Region).Contains p) : ¬(innerLink c.cpu).Contains p :=
    fun link => stackApart p ⟨(liftRange p).2 link, h⟩
  have noLinkR (p : Val) (h : (⟨site.right s, 32⟩ : Region).Contains p) : ¬(innerLink c.cpu).Contains p :=
    fun link => rightApart p ⟨(liftRange p).2 link, h⟩
  have valueL : (readLimbs child.mem (leftRegion child).base).value = encodeValue a := by
    rw [leftArea, wroteLink.read_scalar outValid (by decide : 32 ≤ 32) noLinkL]
    exact aValue
  have valueR : (readLimbs child.mem (rightRegion child).base).value = encodeValue b := by
    rw [rightArea, wroteLink.read_scalar rightValid (by decide : 32 ≤ 32) noLinkR]
    exact bValue
  have areas : ProductAreas child := by
    refine ⟨(inner_spill childSP).symm ▸ spillValid, leftArea.symm ▸ outValid, rightArea.symm ▸ rightValid,
      outArea.symm ▸ area_valid c (by decide : 80 + 32 ≤ 168), ?_, ?_⟩
    · rw [inner_spill childSP, leftArea]
      exact fun p h => stackApart p ⟨(liftRange p).1 h.1, h.2⟩
    · rw [inner_spill childSP, rightArea]
      exact fun p h => rightApart p ⟨(liftRange p).1 h.1, h.2⟩
  have range : (readLimbs child.mem (rightRegion child).base).value < Crypto.Kzg.FrSub.modulus :=
    valueR.symm ▸ encoded_canonical b
  have innerMemory := memory.trans (wroteLink.weaken (fun p h => Or.inl (area_inside c (by decide : 40 + 8 ≤ 168) p h)))
  have inputs := child_inputs c child atPC active childSP innerMemory areas range
  have call := site.call_path c pc live sp wrapper
  have exec : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  have permissions := product_grants c child childSP areas.left areas.right areas.output
    (by rw [leftArea]; exact fun p h => Or.inr (allowedL p h))
    (by rw [rightArea]; exact allowedR) (by rw [outArea]; exact fun p h => Or.inl (temporary_inside c p h))
  have innerSeparate : (Crypto.Kzg.FrMul.X86_64.stackRegion child).Disjoint (resultRegion child) := by
    rw [inner_stack childSP, outArea]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stack_valid
      (by decide : 0 + 48 ≤ 80) (by decide : 80 + 32 ≤ 168)
  have data : ProductData base c.authority child :=
    ⟨areas, (inner_stack childSP).symm ▸ stackValid, innerSeparate, inputs,
      call.keeps_code exec image, c.multiplyCode, permissions, childLink.symm ▸ linkTarget⟩
  have actual := data.execute a b valueL valueR
  refine ⟨call.append actual.path,
    ⟨inputs, actual.pc.trans childLink, ?_, actual.live, ?_, ?_, outArea,
      leftArea.symm ▸ temporaryApartL, rightArea.symm ▸ temporaryApartR, ?_⟩⟩
  · change (productOutput child).regs.get .rsp = _
    rw [actual.stack, childSP, ← sp, BitVec.sub_add_cancel]
  · intro r member
    have stepForms : child.regs.get r = (site.args s).regs.get r := by
      have separate : GPR.rsp ≠ r := by
        intro eq
        subst r
        exact (by decide : GPR.rsp ∉ [.rbx, .rbp, .r12, .r13, .r14, .r15]) member
      change (site.called s).regs.get r = _
      rw [entry, Regs.get_set_ne _ _ _ _ separate]
    have native : (site.childResult s).regs.get r = child.regs.get r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · exact actual.rbx
      · exact actual.rbp
      · exact actual.r12
      · exact actual.r13
      · exact actual.r14
      · exact actual.r15
    exact native.trans (stepForms.trans (args.keep r member))
  · have value := actual.value
    rw [outArea] at value
    exact value
  · intro p unused
    have noSpill : ¬(scratchRegion child).Contains p := by
      rw [inner_spill childSP]
      exact fun h => unused (.inl h)
    have noOut : ¬(resultRegion child).Contains p := by
      rw [outArea]
      exact fun h => unused (.inr (.inr h))
    exact (actual.frame p noSpill noOut).trans (wroteLink p (fun h => unused (.inr (.inl h))))

end Crypto.Kzg.ShiftVals.X86_64
