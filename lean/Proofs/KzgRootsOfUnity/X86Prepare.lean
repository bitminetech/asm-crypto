import Proofs.KzgRootsOfUnity.X86DataSequences
import Proofs.KzgRootsOfUnity.X86PreludeTrace
import Proofs.KzgRootsOfUnity.X86ExponentMemory
import Proofs.KzgRootsOfUnity.X86GenerateInvoke

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrPow (ExponentWords limb)

def prepareGeneratorCode := prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]

def prepLoaded (s : Cpu) := execute exponentLoads (afterScan s)
def prepShifted (s : Cpu) := afterExponentShift (prepLoaded s)
def prepStored (s : Cpu) := execute exponentStores (prepShifted s)

def preparationEvents (s : Cpu) :=
  (((publicEvents (enter ++ [bsr]) s ++ publicEvents exponentLoads (afterScan s)) ++
    publicEvents exponentShift (prepLoaded s)) ++ publicEvents exponentStores (prepShifted s)) ++
    publicEvents prepareGeneratorCode (prepStored s)

structure PreparationPublic (base : Val) (s : Cpu) : Prop where
  scanPC : (afterScan s).rip = base + 0x18#64
  loadedLive : (prepLoaded s).ms = none
  loadedPC : (prepLoaded s).rip = base + 0x34#64
  shiftedLive : (prepShifted s).ms = none
  shiftedPC : (prepShifted s).rip = base + 0x43#64
  shiftedStack : (prepShifted s).regs.get .rsp = locals s
  storedLive : (prepStored s).ms = none
  storedPC : (prepStored s).rip = base + 0x56#64
  storedStack : (prepStored s).regs.get .rsp = locals s

theorem preparation_events_public {base : Val} {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (a : PreparationPublic base s) (b : PreparationPublic base t) :
    preparationEvents s = preparationEvents t := by
  have stack : locals s = locals t := congrArg (· - 120#64) sp
  unfold preparationEvents prepareGeneratorCode
  rw [entry_events_public pc sp ls lt, loads_public (a.scanPC.trans b.scanPC.symm) a.loadedLive b.loadedLive,
    shifts_public (a.loadedPC.trans b.loadedPC.symm) a.shiftedLive b.shiftedLive,
    stores_public (a.shiftedPC.trans b.shiftedPC.symm) (a.shiftedStack.trans (stack.trans b.shiftedStack.symm))
      a.storedLive b.storedLive,
    generator_call_public (a.storedPC.trans b.storedPC.symm) (a.storedStack.trans (stack.trans b.storedStack.symm))
      a.storedLive b.storedLive]

structure Prepared {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 100 ∧ LinkedReplay base c.authority s events out
  arguments : GeneratorArgs s out base
  table : out.regs.get .rbx = s.regs.get .rdi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  saves : ∀ p, (savedArea s).Contains p → out.mem.read p = (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).mem.read p
  exponentWords : ∀ i : Fin 4,
    out.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) = (ExponentWords.ofNat (exponent order)).word i.val
  publicFacts : PreparationPublic base s
  exactTrace : LinkedReplay base c.authority s (preparationEvents s) out

private theorem load_keeps (base : Val) (s : Cpu) (r : GPR)
    (outside : ∀ d ∈ [GPR.r8, .r9, .r10, .r11], d ≠ r) :
    (loadedExponent base s).regs.get r = s.regs.get r := by
  change ((((s.regs.set .r8 _).set .r9 _).set .r10 _).set .r11 _).get r = _
  rw [Regs.get_set_ne _ _ _ _ (outside .r11 (by simp)), Regs.get_set_ne _ _ _ _ (outside .r10 (by simp)),
    Regs.get_set_ne _ _ _ _ (outside .r9 (by simp)), Regs.get_set_ne _ _ _ _ (outside .r8 (by simp))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem prepare_exponent {base : Val} {s : Cpu} {k : Nat} (c : Invocation base s (2 ^ k))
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
    (load_sequence c scan.rip scan.live) loadedLive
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
    (throughShift.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) (store_sequence c stack shiftLive) eLive
  have throughStore := throughShift.append stores
  have entryCanonical : canonical (fromU64Base base) = true := by
    have granted := (c.code .generator).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using granted.1
  have returnCanonical : canonical (base + 0x65#64) = true :=
    ((c.code .roots).code 0x65 (by decide +kernel)).1
  let code := prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]
  let out := execute code e
  have effect := call_generator_effect ePc eLive entryCanonical
  have live : out.ms = none := by
    change (execute code e).ms = none
    rw [effect]
    exact eLive
  have path := fragment_replay exponent_fragments.2.2.2 ePc
    (throughStore.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots)
    (generator_call_data c eStack eLive) live
  have childArgs : GeneratorArgs s out base := by
    refine ⟨?_, live, ?_, ?_, ?_, ?_, returnCanonical⟩
    all_goals dsimp only [out]
    all_goals rw [effect]
    · simp [eStack, childStack]
    · simp [eStack]
    · simp
    · simp [read64_write64]
  refine ⟨out, ⟨_, ?_, throughStore.append path⟩, childArgs, ?_, ?_, ?_, ?_,
    ⟨scan.rip, loadedLive, loadedPc, shiftLive, shiftedPc, stack, eLive, ePc, eStack⟩,
    throughStore.append path⟩
  · simp only [List.length_append, public_length]
    decide +kernel
  · dsimp only [out]
    rw [effect]
    simp only [show GPR.rsp ≠ .rbx by decide, show GPR.rdi ≠ .rbx by decide,
      show GPR.rsi ≠ .rbx by decide, Regs.get_set_ne]
    exact (eReg _).trans ((shiftedReg _ (by decide +kernel)).trans scan.output)
  · dsimp only [out]
    rw [effect]
    simp only [show GPR.rsp ≠ .rbp by decide, show GPR.rdi ≠ .rbp by decide,
      show GPR.rsi ≠ .rbp by decide, Regs.get_set_ne]
    exact (eReg _).trans ((shiftedReg _ (by decide +kernel)).trans scan.count)
  · intro p member
    have linkArea : (⟨childStack s, 8⟩ : Region) = Crypto.HMACSHA256.regionSlice (stackArea s) 168 8 := linkage_slice s
    have expArea : (⟨locals s, 32⟩ : Region) = Crypto.HMACSHA256.regionSlice (stackArea s) 176 32 := exponent_slice s
    have noLink : ¬(⟨childStack s, 8⟩ : Region).Contains p := by
      rw [linkArea]
      exact fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackValid
        (by change 168 + 8 ≤ 248; decide) (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
    have noExp : ¬(⟨locals s, 32⟩ : Region).Contains p := by
      rw [expArea]
      exact fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackValid
        (by change 176 + 32 ≤ 248; decide) (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
    have linkValid : (⟨childStack s, 8⟩ : Region).Valid := by
      rw [linkArea]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 168 + 8 ≤ 296; decide)
    have expValid : (⟨locals s, 32⟩ : Region).Valid := by
      rw [expArea]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 176 + 32 ≤ 296; decide)
    have linkApart : 8 ≤ (p - (e.regs.get .rsp - 8#64)).toNat := by
      rw [eStack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ linkValid p noLink
    have expApart : 32 ≤ (p - d.regs.get .rsp).toNat := by
      rw [stack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ expValid p noExp
    have aMem : a.mem = (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).mem := scan.memory
    have bMem : b.mem = a.mem := by
      dsimp only [b]
      rw [loadState]
      rfl
    have storedMem : e.mem = storeExponentWords d := by dsimp only [e]; rw [eState]
    dsimp only [out]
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
      dsimp only [out]
      rw [effect]
    have storedMem : e.mem = storeExponentWords d := by
      dsimp only [e]
      rw [eState]
    have same := word_after_link e.mem (e.regs.get .rsp) (base + 0x65#64) i
    rw [← linkMemory, eStack, storedMem] at same
    have stored := stored_word d i
    rw [stack] at stored
    exact same.trans (stored.trans (exponent_word_register b k lower upper loadedCount loadedLive w0 w1 w2 w3 i))

end Crypto.Kzg.RootsOfUnity.X86_64
