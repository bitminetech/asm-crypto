import Proofs.KzgRootsOfUnity.Qualified.X86DataSequences
import Proofs.KzgRootsOfUnity.Qualified.X86ExponentMemory

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrPow (ExponentWords limb)

structure GeneratorArgs (entry s : Cpu) (base : Val) : Prop where
  pc : s.rip = fromU64Base base
  live : s.ms = none
  stack : s.regs.get .rsp = childStack entry
  input : s.regs.get .rdi = (generatorLiteral base).base
  output : s.regs.get .rsi = entry.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 0x65#64
  returnCanonical : canonical (base + 0x65#64) = true

def preparationEvents (s : Cpu) : List Event :=
  let a := afterScan s
  let b := execute exponentLoads a
  let d := afterExponentShift b
  let e := execute exponentStores d
  (((publicEvents (enter ++ [bsr]) s ++ publicEvents exponentLoads a) ++
    publicEvents exponentShift b) ++ publicEvents exponentStores d) ++
    publicEvents (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) e

structure Prepared {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 100 ∧ LinkedReplay base c.authority s events out
  canonicalTrace : LinkedReplay base c.authority s (preparationEvents s) out
  arguments : GeneratorArgs s out base
  table : out.regs.get .rbx = s.regs.get .rsi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  saves : ∀ p, (savedArea s).Contains p → out.mem.read p = (afterRootFrame s).mem.read p
  exponentWords : ∀ i : Fin 4,
    out.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) = (ExponentWords.ofNat (exponent order)).word i.val

private theorem load_keeps (base : Val) (s : Cpu) (r : GPR)
    (outside : ∀ d ∈ [GPR.r8, .r9, .r10, .r11], d ≠ r) :
    (loadedExponent base s).regs.get r = s.regs.get r := by
  change ((((s.regs.set .r8 _).set .r9 _).set .r10 _).set .r11 _).get r = _
  rw [Regs.get_set_ne _ _ _ _ (outside .r11 (by simp)), Regs.get_set_ne _ _ _ _ (outside .r10 (by simp)),
    Regs.get_set_ne _ _ _ _ (outside .r9 (by simp)), Regs.get_set_ne _ _ _ _ (outside .r8 (by simp))]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1800000 in
theorem prepare_exponent {base : Val} {s : Cpu} {k : Nat} (c : ScopedInvocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) : ∃ out, Prepared c out := by
  have scan := entered_scan c upper
  let a := afterScan s
  let b := execute exponentLoads a
  have loadState := load_exponent scan.rip scan.live
  have loadedPc : b.rip = base + 0x34#64 := by
    change (execute exponentLoads a).rip = _
    rw [loadState]
    change a.rip + 28#64 = _
    rw [scan.rip, BitVec.add_assoc]
    rfl
  have loadedLive : b.ms = none := by
    change (execute exponentLoads a).ms = none
    rw [loadState]
    exact scan.live
  have loadedReg (r : GPR) (outside : ∀ d ∈ [GPR.r8, .r9, .r10, .r11], d ≠ r) :
      b.regs.get r = a.regs.get r := by
    change (execute exponentLoads a).regs.get r = _
    rw [loadState]
    exact load_keeps _ _ _ outside
  have loadedCount : b.regs.get .rcx = BitVec.ofNat 64 k := (loadedReg _ (by decide +kernel)).trans scan.shift
  have loads := fragment_replay exponent_fragments.1 scan.rip
    (scan.path.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots)
    (load_sequence c.toInvocation scan.rip scan.live) loadedLive
  have throughLoad := scan.path.append loads
  let d := afterExponentShift b
  have ⟨_, _, _, _, shiftPc, shiftMem, shiftLive⟩ := exponent_shift_words b k lower upper loadedCount loadedLive
  have shiftedPc : d.rip = base + 0x43#64 := by
    rw [shiftPc, loadedPc, BitVec.add_assoc]
    rfl
  have shiftedReg (r : GPR) (outside : ∀ dst ∈ [GPR.r8, .r9, .r10, .r11], dst ≠ r) :
      d.regs.get r = a.regs.get r :=
    (exponent_shift_keeps b r outside k lower upper loadedCount loadedLive).trans (loadedReg _ outside)
  have stack : d.regs.get .rsp = locals s := (shiftedReg _ (by decide +kernel)).trans scan.stack
  have shifts := fragment_replay exponent_fragments.2.1 loadedPc
    (throughLoad.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots)
    (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩)
    shiftLive
  have throughShift := throughLoad.append shifts
  let e := execute exponentStores d
  have eState := store_exponent d shiftLive
  have ePc : e.rip = base + 0x56#64 := by
    dsimp only [e]
    rw [eState]
    change d.rip + 19#64 = _
    rw [shiftedPc, BitVec.add_assoc]
    rfl
  have eLive : e.ms = none := by
    dsimp only [e]
    rw [eState]
    exact shiftLive
  have eReg (r : GPR) : e.regs.get r = d.regs.get r := by
    dsimp only [e]
    rw [eState]
  have eStack : e.regs.get .rsp = locals s := (eReg _).trans stack
  have stores := fragment_replay exponent_fragments.2.2.1 shiftedPc
    (throughShift.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) (store_sequence c.toInvocation stack shiftLive) eLive
  have throughStore := throughShift.append stores
  have entryCanonical : canonical (fromU64Base base) = true := by
    have granted := (c.code .generator).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using granted.1
  have returnCanonical : canonical (base + 0x65#64) = true :=
    ((c.code .roots).code 0x65 (by decide +kernel)).1
  let code := prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]
  let out := execute code e
  have effect : out = generatorEntry base e := call_generator_effect ePc eLive entryCanonical
  have pc := generator_entry_pc base e
  have liveReg := generator_entry_live base e
  have spReg := generator_entry_stack base e
  have src := generator_entry_input base e
  have dst := generator_entry_output base e
  have table := generator_entry_table base e
  have size := generator_entry_order base e
  have link := generator_entry_return base e
  have live : out.ms = none := by rw [effect, liveReg, eLive]
  have path := fragment_replay exponent_fragments.2.2.2 ePc
    (throughStore.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots)
    (generator_call_data c.toInvocation ePc eStack eLive) live
  have tableReg : e.regs.get .rbx = s.regs.get .rsi := by
    rw [eReg, shiftedReg .rbx (by decide +kernel)]
    exact scan.output
  have orderReg : e.regs.get .rbp = BitVec.ofNat 64 (2 ^ k) := by
    rw [eReg, shiftedReg .rbp (by decide +kernel)]
    exact scan.count
  have childArgs : GeneratorArgs s out base := by
    rw [effect]
    exact ⟨pc, liveReg.trans eLive, spReg.trans (congrArg (· - 8#64) eStack),
      src, dst.trans tableReg, link, returnCanonical⟩
  refine ⟨out, ⟨_, ?_, throughStore.append path⟩, throughStore.append path, childArgs, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, public_length]
    decide +kernel
  · rw [effect, table, tableReg]
  · rw [effect, size, orderReg]
  · intro p member
    have linkArea : (⟨childStack s, 8⟩ : Region) = Crypto.HMACSHA256.regionSlice (stackArea s) 200 8 := linkage_slice s
    have expArea : (⟨locals s, 32⟩ : Region) = Crypto.HMACSHA256.regionSlice (stackArea s) 208 32 := exponent_slice s
    have noLink : ¬(⟨childStack s, 8⟩ : Region).Contains p := by
      rw [linkArea]
      exact fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackValid
        (by change 200 + 8 ≤ 280; decide) (by change 280 + 48 ≤ 328; decide) p ⟨hit, member⟩
    have noExp : ¬(⟨locals s, 32⟩ : Region).Contains p := by
      rw [expArea]
      exact fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackValid
        (by change 208 + 32 ≤ 280; decide) (by change 280 + 48 ≤ 328; decide) p ⟨hit, member⟩
    have linkValid : (⟨childStack s, 8⟩ : Region).Valid := by
      rw [linkArea]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
    have expValid : (⟨locals s, 32⟩ : Region).Valid := by
      rw [expArea]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 208 + 32 ≤ 328; decide)
    have linkApart : 8 ≤ (p - (e.regs.get .rsp - 8#64)).toNat := by
      rw [eStack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ linkValid p noLink
    have expApart : 32 ≤ (p - d.regs.get .rsp).toNat := by
      rw [stack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ expValid p noExp
    have aMem : a.mem = (afterRootFrame s).mem := scan.memory
    have bMem : b.mem = a.mem := by
      dsimp only [b]
      rw [loadState]
      rfl
    have storedMem : e.mem = storeExponentWords d := by dsimp only [e]; rw [eState]
    rw [effect]
    change (e.mem.writeSize .q (e.regs.get .rsp - 8#64) (base + 0x65#64)).read p = _
    rw [Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ linkApart, storedMem,
      store_exponent_outside _ _ expApart, shiftMem, bMem, aMem]
  · have listed : exponentPool base ∈ fixedRegions base s := by simp [fixedRegions]
    have source (i : Fin 4) : a.mem.readSize .q (poolAddress base + BitVec.ofNat 64 (8 * i.val)) =
        limb modulusMinusOne i.val :=
      (c.fixed_word scan.path listed _ (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans
        (c.exponentBytes i)
    have w0 : b.regs.get .r8 = limb modulusMinusOne 0 := by
      dsimp only [b]
      rw [loadState]
      simpa [loadedExponent] using source 0
    have w1 : b.regs.get .r9 = limb modulusMinusOne 1 := by
      dsimp only [b]
      rw [loadState]
      simpa [loadedExponent] using source 1
    have w2 : b.regs.get .r10 = limb modulusMinusOne 2 := by
      dsimp only [b]
      rw [loadState]
      simpa [loadedExponent] using source 2
    have w3 : b.regs.get .r11 = limb modulusMinusOne 3 := by
      dsimp only [b]
      rw [loadState]
      simpa [loadedExponent] using source 3
    intro i
    have linkMemory : out.mem = e.mem.writeSize .q (e.regs.get .rsp - 8#64) (base + 0x65#64) := by
      rw [effect]
      rfl
    have storedMem : e.mem = storeExponentWords d := by
      dsimp only [e]
      rw [eState]
    have same := word_after_link e.mem (e.regs.get .rsp) (base + 0x65#64) i
    rw [← linkMemory, eStack, storedMem] at same
    have stored := stored_word d i
    rw [stack] at stored
    exact same.trans (stored.trans (exponent_word_register b k lower upper loadedCount loadedLive w0 w1 w2 w3 i))

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
