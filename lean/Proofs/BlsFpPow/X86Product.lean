import Proofs.BlsFpPow.X86ChildAuthority
import Proofs.X86_64.Memory64

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

private theorem nested_return (base : Val) (site : Site) (s : Cpu) :
    let t := entryState base site s
    t.mem.readSize .q (t.regs.get .rsp) = returnAddress base site := by
  simp only [entryState, Regs.get_set_same]
  exact read64_write64 _ _ _

private theorem resume_bounds : ∀ site : Site, siteOffset site + 5 < byteLength x86Instructions := by
  decide +kernel

private theorem return_canonical {base : Val} (c : Invocation base) (site : Site) : canonical (returnAddress base site) = true := by
  unfold returnAddress callAddress
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact (c.wrapperRights.code _ (resume_bounds site)).1

private theorem child_register (base : Val) (site : Site) (s : Cpu) (reg : GPR) (different : reg ≠ .rsp) :
    (entryState base site s).regs.get reg = s.regs.get reg := by
  simp [entryState, Regs.get_set_ne, Ne.symm different]

private theorem nested_aligned {base : Val} (c : Invocation base) (site : Site) {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) :
    ((entryState base site s).regs.get .rsp).toNat % 16 = 8 := by
  rw [(call_restores_address site base s).2, innerStack, stack]
  change (c.cpu.regs.get .rsp - 48#64 - 824#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 880#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

private theorem slot_aligned {base : Val} (c : Invocation base) (i : Slot) : (slot c.cpu i).base.toNat % 8 = 0 := by
  rw [slot_address]
  change ((c.cpu.regs.get .rsp - 48#64 - 824#64) + BitVec.ofNat 64 (48 * i.val)).toNat % 8 = 0
  rw [BitVec.sub_sub]
  change ((c.cpu.regs.get .rsp - 872#64) + BitVec.ofNat 64 (48 * i.val)).toNat % 8 = 0
  have aligned : (c.cpu.regs.get .rsp - 872#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
    decide
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned,
    BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

private theorem slot_alias {base : Val} (c : Invocation base) (i j : Slot) :
    (slot c.cpu i).base = (slot c.cpu j).base ∨ (slot c.cpu i).Disjoint (slot c.cpu j) := by
  rcases lt_trichotomy i.val j.val with first | equal | second
  · exact .inr (slot_separate c i j first)
  · exact .inl (congrArg (fun k : Slot => (slot c.cpu k).base) (Fin.ext equal))
  · exact .inr (fun p both => slot_separate c j i second p ⟨both.2, both.1⟩)

structure ProductOperands {base : Val} (c : Invocation base) (site : Site) (s : Cpu) (dst lhs rhs : Slot) : Prop where
  active : s.ms = none
  stack : s.regs.get .rsp = localStack c.cpu
  output : s.regs.get .rdi = (slot c.cpu dst).base
  left : s.regs.get .rsi = (slot c.cpu lhs).base
  right : s.regs.get .rdx = (slot c.cpu rhs).base
  modulus : Crypto.BlsFpMul.X86_64.modulusWords (entryState base site s) (calleeBase base) = Crypto.BlsFpNeg.modulusWords
  inverse : Crypto.BlsFpMul.X86_64.constantWord (entryState base site s) (calleeBase base) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  reduced : (Crypto.BlsFpMul.X86_64.readLimbs (entryState base site s).mem (slot c.cpu rhs).base).value <
    Crypto.BlsFpNeg.modulus

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
def child_invocation {base : Val} (c : Invocation base) (site : Site) (s : Cpu) (dst lhs rhs : Slot)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) (entryState base site s)) :
    Crypto.BlsFpMul.X86_64.Invocation (calleeBase base) := by
  let entry := entryState base site s
  let access := childAuthority (calleeBase base) entry c.authority
  have dest : Crypto.BlsFpMul.X86_64.resultRegion entry = slot c.cpu dst := by
    change Region.mk (entry.regs.get .rdi) 48 = _
    rw [child_register _ _ _ _ (by decide), args.output]
    rfl
  have first : Crypto.BlsFpMul.X86_64.leftRegion entry = slot c.cpu lhs := by
    change Region.mk (entry.regs.get .rsi) 48 = _
    rw [child_register _ _ _ _ (by decide), args.left]
    rfl
  have second : Crypto.BlsFpMul.X86_64.rightRegion entry = slot c.cpu rhs := by
    change Region.mk (entry.regs.get .rdx) 48 = _
    rw [child_register _ _ _ _ (by decide), args.right]
    rfl
  have geometry := child_geometry (base := base) site args.stack
  have save := geometry.1
  have link := geometry.2.1
  have stack := geometry.2.2
  have slotRead (i : Slot) (p : Val) (inside : (slot c.cpu i).Contains p) := c.stackRead p (slot_in_frame c i inside)
  have codeAccess (p : Val) (inside : (productArea base).Contains p) : canonical p = true ∧ c.authority.executable p := by
    unfold Region.Contains at inside
    change (calleeBase base).toNat ≤ p.toNat ∧
      p.toNat < (calleeBase base).toNat + byteLength Crypto.BlsFpMul.x86Instructions at inside
    have offset : p.toNat - (calleeBase base).toNat < byteLength Crypto.BlsFpMul.x86Instructions := by
      omega
    have address : (calleeBase base) + BitVec.ofNat 64 (p.toNat - (calleeBase base).toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      have distance : p.toNat - (calleeBase base).toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt distance,
        Nat.add_sub_of_le inside.1, Nat.mod_eq_of_lt p.isLt]
    simpa only [address] using (c.productRights.code _ offset)
  refine {
    cpu := entry
    authority := access
    pc := rfl
    live := args.active
    code := code
    stackAligned := nested_aligned c site args.stack
    leftAligned := first.symm ▸ slot_aligned c lhs
    rightAligned := second.symm ▸ slot_aligned c rhs
    resultAligned := dest.symm ▸ slot_aligned c dst
    poolAligned := c.poolAligned
    codeExtent := c.productExtent
    codeAccess := fun p inCode => ⟨(codeAccess p inCode).1, child_authority_code inCode (codeAccess p inCode).2⟩
    executableReadOnly := fun p execute write => c.productRights.separate p execute.1 write.1
    left := ⟨first.symm ▸ slot_valid c lhs, fun p h => ⟨(slotRead lhs p (first ▸ h)).1, child_authority_left h (slotRead lhs p (first ▸ h)).2⟩⟩
    right := ⟨second.symm ▸ slot_valid c rhs, fun p h => ⟨(slotRead rhs p (second ▸ h)).1, child_authority_right h (slotRead rhs p (second ▸ h)).2⟩⟩
    pool := ⟨c.constants.extent, fun p h => ⟨(c.constants.read p h).1, child_authority_pool h (c.constants.read p h).2⟩⟩
    stackExtent := stack.symm ▸ child_stack_valid c
    stackResult := by rw [stack, dest]; exact child_stack_slot c dst
    scratch := ⟨save.symm ▸ child_save_valid c, fun p h => by
      have grant := c.stackRead p (child_save_in_frame c (save ▸ h))
      exact ⟨grant.1, child_authority_scratch_read h grant.2⟩⟩
    scratchWrite := fun p h => by
      have grant := c.stackWrite p (child_save_in_frame c (save ▸ h))
      exact ⟨grant.1, child_authority_scratch_write h grant.2⟩
    scratchLeft := ?_
    scratchRight := ?_
    scratchPool := fun p h => c.stackPool p ⟨child_save_in_frame c (save ▸ h.1), h.2⟩
    link := ⟨link.symm ▸ child_return_valid c, fun p h => by
      have grant := c.stackRead p (child_link_in_frame c (link ▸ h))
      exact ⟨grant.1, child_authority_link h grant.2⟩⟩
    resultExtent := dest.symm ▸ slot_valid c dst
    resultWrite := fun p h => by
      have grant := c.stackWrite p (slot_in_frame c dst (dest ▸ h))
      exact ⟨grant.1, child_authority_output h grant.2⟩
    permissions := child_authority_scoped _ _ _
    returnCanonical := (nested_return base site s).symm ▸ return_canonical c site
    modulusImage := args.modulus
    inverseImage := args.inverse
    leftAlias := by rw [dest, first]; exact slot_alias c dst lhs
    rightAlias := by rw [dest, second]; exact slot_alias c dst rhs
    rightBound := by rw [second]; exact args.reduced }
  · rw [save, first]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega)
      (by change 64 + 48 * lhs.val + 48 ≤ 936; have := lhs.isLt; omega)
  · rw [save, second]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega)
      (by change 64 + 48 * rhs.val + 48 ≤ 936; have := rhs.isLt; omega)

def productOutput (base : Val) (site : Site) (s : Cpu) : Cpu :=
  execute Crypto.BlsFpMul.X86_64.code (entryState base site s)

private theorem child_entry {base : Val} (c : Invocation base) (site : Site) (s : Cpu) (dst lhs rhs : Slot)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) (entryState base site s)) :
    (child_invocation c site s dst lhs rhs args code).cpu = entryState base site s := rfl

private theorem child_grants_eq {base : Val} (c : Invocation base) (site : Site) (s : Cpu) (dst lhs rhs : Slot)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) (entryState base site s)) :
    (child_invocation c site s dst lhs rhs args code).authority = childAuthority (calleeBase base) (entryState base site s) c.authority := rfl

structure ProductResult (base : Val) (site : Site) (s t : Cpu) (answer : Crypto.BlsFpNeg.Words) : Prop where
  result : Crypto.BlsFpMul.X86_64.NativeResult (entryState base site s) t answer
  left : Crypto.BlsFpMul.X86_64.wordsAt (Crypto.BlsFpMul.X86_64.pushed (entryState base site s)).mem
      ((entryState base site s).regs.get .rsi) =
    Crypto.BlsFpMul.X86_64.wordsAt (entryState base site s).mem ((entryState base site s).regs.get .rsi)
  right : Crypto.BlsFpMul.X86_64.wordsAt (Crypto.BlsFpMul.X86_64.pushed (entryState base site s)).mem
      ((entryState base site s).regs.get .rdx) =
    Crypto.BlsFpMul.X86_64.wordsAt (entryState base site s).mem ((entryState base site s).regs.get .rdx)
  returnPC : t.rip = returnAddress base site
  stack : t.regs.get .rsp = s.regs.get .rsp
  frame : ∀ p, ¬(Crypto.BlsFpMul.X86_64.scratchRegion (entryState base site s)).Contains p →
    ¬(Crypto.BlsFpMul.X86_64.resultRegion (entryState base site s)).Contains p →
    t.mem.read p = (entryState base site s).mem.read p

theorem ProductResult.value {base : Val} {site : Site} {s t : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (r : ProductResult base site s t answer) :
    answer.value = Crypto.BlsFpMul.referenceValue
      (Crypto.BlsFpMul.X86_64.readLimbs (entryState base site s).mem (s.regs.get .rsi)).value
      (Crypto.BlsFpMul.X86_64.readLimbs (entryState base site s).mem (s.regs.get .rdx)).value := by
  have expected := r.result.value
  rw [r.left, r.right, Crypto.BlsFpMul.X86_64.pack_words, Crypto.BlsFpMul.X86_64.pack_words,
    child_register base site s .rsi (by decide), child_register base site s .rdx (by decide)] at expected
  exact expected

theorem ProductResult.written {base : Val} {site : Site} {s t : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (r : ProductResult base site s t answer) : Crypto.BlsFpMul.X86_64.readLimbs t.mem (s.regs.get .rdi) = answer := by
  have memory := r.result.memory
  rw [child_register base site s .rdi (by decide)] at memory
  have limb (i : Fin 6) : t.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.BlsFpNeg.ARM64.nthWord answer i.val := by
    rw [Crypto.X86_64.byteView_read64, memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := limb 0
  have b := limb 1
  have d := limb 2
  have e := limb 3
  have f := limb 4
  have g := limb 5
  cases answer
  simp [Crypto.BlsFpMul.X86_64.readLimbs, Crypto.BlsFpNeg.ARM64.nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

private theorem child_frame {base : Val} (site : Site) {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (scratch : (Crypto.BlsFpMul.X86_64.scratchRegion (entryState base site s)).Valid)
    (destination : (Crypto.BlsFpMul.X86_64.resultRegion (entryState base site s)).Valid)
    (done : Crypto.BlsFpMul.X86_64.NativeResult (entryState base site s) out answer) :
    ∀ p, ¬(Crypto.BlsFpMul.X86_64.scratchRegion (entryState base site s)).Contains p →
      ¬(Crypto.BlsFpMul.X86_64.resultRegion (entryState base site s)).Contains p →
      out.mem.read p = (entryState base site s).mem.read p := by
  let entry := entryState base site s
  intro p outsideStack outsideResult
  have pastStack := Crypto.ARM64.Imported.caller_outside_delta _ scratch p outsideStack
  have pastResult := Crypto.ARM64.Imported.caller_outside_delta _ destination p outsideResult
  have frame : (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView entry.mem).cells p := by
    rw [done.memory]
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ pastResult).trans
      (Crypto.BlsFpMul.X86_64.pushed_byte entry p pastStack)
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell p frame

def productEvents (base : Val) (site : Site) (s : Cpu) : List Event :=
  [callEvents site s] ++ Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code (entryState base site s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem execute_product_exact {base : Val} (c : Invocation base) (site : Site) {s : Cpu} (dst lhs rhs : Slot)
    (args : ProductOperands c site s dst lhs rhs) (pc : s.rip = callAddress base site)
    (wrapper : loaded x86Instructions base s) (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ answer, Native base c.authority s (productEvents base site s) (productOutput base site s) ∧
      ProductResult base site s (productOutput base site s) answer ∧
      Crypto.BlsFpMul.X86_64.Inputs (entryState base site s) (calleeBase base) := by
  let entry := entryState base site s
  have entered := call_replay site pc args.active c.calleeTarget wrapper (call_grants c site pc args.stack (call_bound site))
  have code : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) entry := entered.keeps_code c.productRights child
  let inv := child_invocation c site s dst lhs rhs args code
  have invCpu : inv.cpu = entry := child_entry c site s dst lhs rhs args code
  have invAuthority : inv.authority = childAuthority (calleeBase base) entry c.authority :=
    child_grants_eq c site s dst lhs rhs args code
  have result := Crypto.BlsFpMul.X86_64.native_result inv.cpu (calleeBase base) inv.inputs inv.stackExtent inv.resultExtent
    inv.stackResult inv.returnCanonical
  have entryPC : inv.cpu.rip = calleeBase base + BitVec.ofNat 64 0 := by simpa using inv.pc
  obtain ⟨bodyEvents, path⟩ := Crypto.BlsFpMul.X86_64.fragment_replay Crypto.BlsFpMul.X86_64.image_checked entryPC inv.code
    inv.codeRights (Crypto.BlsFpMul.X86_64.call_grants inv.inputs inv.dataRights) result.live
  have scratch := inv.scratch.extent
  have destination := inv.resultExtent
  have lhsWords := inv.leftWord
  have rhsWords := inv.rightWord
  have inputs := inv.inputs
  rw [invAuthority, invCpu] at path
  rw [invCpu] at result scratch destination lhsWords rhsWords inputs
  have observed := path.observes
  rw [observed] at path
  have native : Native base c.authority entry
      (Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code entry) (productOutput base site s) := by
    simpa only [List.append_nil] using Native.product (product_weaken path) (.done _)
  have returned := result.returns.trans (nested_return base site s)
  have stack := result.stack.trans (congrArg (· + 8#64) (call_restores_address site base s).2)
  have original : innerStack s + 8#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  exact ⟨_, .wrapper entered native, ⟨result, lhsWords, rhsWords, returned, stack.trans original,
    child_frame site scratch destination result⟩, inputs⟩

theorem execute_product {base : Val} (c : Invocation base) (site : Site) {s : Cpu} (dst lhs rhs : Slot)
    (args : ProductOperands c site s dst lhs rhs) (pc : s.rip = callAddress base site)
    (wrapper : loaded x86Instructions base s) (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ events answer, Native base c.authority s events (productOutput base site s) ∧
      ProductResult base site s (productOutput base site s) answer := by
  obtain ⟨answer, run, result, _⟩ := execute_product_exact c site dst lhs rhs args pc wrapper child
  exact ⟨_, answer, run, result⟩

end Crypto.BlsFpPow.X86_64
