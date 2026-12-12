import Proofs.KzgRootsOfUnity.Qualified.X86PowerInvoke

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrPow (ExponentWords)

def powerCall := preparePower ++ [nearCall x86PowerDelta x86PowerCall]

theorem power_fragment : Wrapper.roots.checkFragment 0x65 powerCall = true := by
  decide +kernel

theorem power_call_data {base : Val} {entry s : Cpu} {order : Nat} (c : Invocation base entry order)
    (stack : s.regs.get .rsp = locals entry) (live : s.ms = none) :
    DataGrants c.authority powerCall s := by
  unfold powerCall
  rw [data_grants_append]
  have sp : (execute preparePower s).regs.get .rsp = locals entry := by
    rw [power_args _ live]
    simpa only [Regs.get_set_ne _ _ _ _ (show GPR.rdi ≠ .rsp by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.rsi ≠ .rsp by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .rsp by decide)] using stack
  exact ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    call_data c x86PowerDelta x86PowerCall sp⟩

theorem enter_power {base : Val} {entry before s : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) (prepared : Prepared c before)
    (converted : Converted base c.authority entry before s) :
    ∃ out, PowerArgs entry out base ∧
      out.mem.readSize .q (out.regs.get .rsp) = base + 0x76#64 ∧
      out.regs.get .rbx = entry.regs.get .rsi ∧ out.regs.get .rbp = BitVec.ofNat 64 order ∧
      (∀ i : Fin 4, out.mem.readSize .q (locals entry + BitVec.ofNat 64 (8 * i.val)) =
        (ExponentWords.ofNat (exponent order)).word i.val) ∧
      out.mem = s.mem.writeSize .q (childStack entry) (base + 0x76#64) ∧
      (∃ events : List Event, events.length ≤ 110 + Crypto.Kzg.FrFromU64.X86_64.stepBound ∧
        LinkedReplay base c.authority entry events out) ∧
      LinkedReplay base c.authority s (publicEvents powerCall s) out := by
  obtain ⟨_, entryBound, entryPath⟩ := prepared.path
  obtain ⟨_, genBound, gen⟩ := converted.trace
  have previous := entryPath.append gen
  have target : canonical (powerBase base) = true := by
    have ok := (c.code .power).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using ok.1
  have returnCanonical : canonical (base + 0x76#64) = true :=
    ((c.code .roots).code 0x76 (by decide +kernel)).1
  let out := execute powerCall s
  have effect := call_power_effect converted.pc converted.live target
  have sp : out.regs.get .rsp = childStack entry := by
    dsimp only [out, powerCall]
    rw [effect]
    simp only [Regs.get_set_same, converted.sp, childStack]
  have table : s.regs.get .rbx = entry.regs.get .rsi := converted.output.trans prepared.table
  have orderReg : s.regs.get .rbp = BitVec.ofNat 64 order := converted.orderReg.trans prepared.orderReg
  have live : out.ms = none := by
    dsimp only [out, powerCall]
    rw [effect]
    exact converted.live
  have link : out.mem.readSize .q (out.regs.get .rsp) = base + 0x76#64 := by
    dsimp only [out, powerCall] at ⊢
    rw [effect]
    simp only [Regs.get_set_same, Crypto.X86_64.read64_write64]
  have outPath := fragment_replay power_fragment converted.pc
    (previous.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots)
    (power_call_data c.toInvocation converted.sp converted.live) live
  refine ⟨out, ⟨?_, live, sp, link.symm ▸ returnCanonical, ?_, ?_, ?_, ?_⟩, link, ?_, ?_, ?_, ?_,
    ⟨_, by simp only [List.length_append, public_length]; have len : powerCall.length ≤ 10 := (by decide); omega,
      previous.append outPath⟩, outPath⟩
  all_goals try (dsimp only [out, powerCall]; rw [effect])
  · simp (config := {decide := true}) [Regs.get_set_ne, table]
  · simp (config := {decide := true}) [Regs.get_set_ne, converted.sp]
  · simp (config := {decide := true}) [Regs.get_set_ne, converted.sp]
  · change (readLimbs (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x76#64))
      (entry.regs.get .rsi)).value = _
    rw [converted.sp]
    have linkValid : (⟨childStack entry, 8⟩ : Region).Valid := by
      rw [linkage_slice]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
    have orderPos : 0 < order := by
      obtain ⟨k, _, _, rfl⟩ := c.validOrder
      exact Nat.two_pow_pos k
    have disjoint : (⟨childStack entry, 8⟩ : Region).Disjoint (element (entry.regs.get .rsi) 0) := by
      rw [linkage_slice]
      exact Crypto.HMACSHA256.disjoint_subsets c.stackTable
        (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide))
        (fun _ hit => element_contains c.tableValid orderPos hit)
    suffices stable : readLimbs (s.mem.writeSize .q (childStack entry) (base + 0x76#64))
        (entry.regs.get .rsi) = readLimbs s.mem (entry.regs.get .rsi) by
      rw [show locals entry - 8#64 = childStack entry from rfl, stable, converted.encoded]
    have word (off : Nat) (fits : off + 8 ≤ 32) :
        (s.mem.writeSize .q (childStack entry) (base + 0x76#64)).readSize .q
          (entry.regs.get .rsi + BitVec.ofNat 64 off) =
        s.mem.readSize .q (entry.regs.get .rsi + BitVec.ofNat 64 off) := by
      apply Mem.readN_congr _ _ _ 8
      intro i inside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let dest := element (entry.regs.get .rsi) 0
      have hit := Crypto.ARM64.Imported.caller_region_contains_offset dest
        (element_valid c.tableValid orderPos) (off + i) (by change off + i < 32; omega)
      have addr : dest.base = entry.regs.get .rsi := by simp [dest, element, outputRegion, Crypto.HMACSHA256.regionSlice]
      rw [addr] at hit
      have outside := Crypto.ARM64.Imported.caller_outside_delta _ linkValid _
        (fun h => disjoint _ ⟨h, hit⟩)
      exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ outside
    have a := word 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
    have b := word 8 (by decide)
    have d := word 16 (by decide)
    have e := word 24 (by decide)
    simpa only [readLimbs, ← Crypto.X86_64.byteView_read64, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl, a, b, d, e]
  · simp (config := {decide := true}) [Regs.get_set_ne, table]
  · simp (config := {decide := true}) [Regs.get_set_ne, orderReg]

  · intro i
    change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x76#64)).readSize .q _ = _
    rw [converted.sp]
    have linkValid : (⟨childStack entry, 8⟩ : Region).Valid := by
      rw [linkage_slice]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
    have expValid : (⟨locals entry, 32⟩ : Region).Valid := by
      rw [exponent_slice]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 208 + 32 ≤ 328; decide)
    refine (Mem.readN_congr _ _ _ 8 ?_).trans (prepared.exponentWords i)
    intro j small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inExp := Crypto.ARM64.Imported.caller_region_contains_offset _ expValid (8 * i.val + j) (by change 8 * i.val + j < 32; have := i.isLt; omega)
    change (⟨locals entry, 32⟩ : Region).Contains (locals entry + BitVec.ofNat 64 (8 * i.val + j)) at inExp
    have expSlice := exponent_slice entry
    rw [expSlice] at inExp
    have noLink : ¬(⟨childStack entry, 8⟩ : Region).Contains (locals entry + BitVec.ofNat 64 (8 * i.val + j)) := by
      rw [linkage_slice]
      exact fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 200 8 208 32 c.stackValid
        (by decide) (by change 208 + 32 ≤ 328; decide) _ ⟨h, inExp⟩
    have noGen : ¬(Crypto.HMACSHA256.regionSlice (stackArea entry) 64 136).Contains
        (locals entry + BitVec.ofNat 64 (8 * i.val + j)) :=
      fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 64 136 208 32 c.stackValid
        (by decide) (by change 208 + 32 ≤ 328; decide) _ ⟨h, inExp⟩
    have noDest : ¬(element (entry.regs.get .rsi) 0).Contains (locals entry + BitVec.ofNat 64 (8 * i.val + j)) := by
      intro h
      have orderPos : 0 < order := by
        obtain ⟨k, _, _, rfl⟩ := c.validOrder
        exact Nat.two_pow_pos k
      exact c.stackTable _ ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stackValid
        (by change 208 + 32 ≤ 328; decide) _ inExp, element_contains c.tableValid orderPos h⟩
    have apart := Crypto.ARM64.Imported.caller_outside_delta _ linkValid _ noLink
    exact (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ apart).trans (converted.frame _ noGen noDest)

  · rw [converted.sp]
    rfl

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
