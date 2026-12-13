import Proofs.KzgShiftVals.RISCVBookends

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (observations Op Replay CodeGrants loaded execute checkFragment fragment_replay)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_iterations)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange write_scalar)
open Crypto.Kzg.FrInverse (encodeValue oneWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open EthLib.Cryptography.Bls (Fr)

private theorem seed_readback (m : Arm64.Memory) (p : Addr) (w : Crypto.P256.ModAdd.Words) :
    readLimbs (writeLimbs m p w) p = w := by
  have slot (n : Fin 4) := Crypto.HMACSHA256.ARM64.writeWords_word m p
    (Crypto.P256.ModAdd.RISCV64.wordAt w) 4 n.val n.isLt (by decide)
  have a := slot 0
  have b := slot 1
  have d := slot 2
  have e := slot 3
  cases w
  simp [readLimbs, writeLimbs, Crypto.P256.ModAdd.RISCV64.wordAt] at a b d e ⊢
  exact ⟨a, b, d, e⟩

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (kept : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih =>
    exact (ih (head.step s) (fun i h => kept i (List.mem_cons_of_mem _ h))).trans
      (head.keeps_register s r (kept head List.mem_cons_self))

theorem locate_keeps (s : CPU) (r : Reg)
    (kept : r ≠ 29#5 ∧ r ≠ 30#5 ∧ r ≠ 7#5) :
    (located s).reg r = s.reg r := by
  apply execute_keeps
  simp only [locateOne, move, scalar, List.mem_cons, List.not_mem_nil, or_false]
  rintro op (rfl | rfl | rfl | rfl)
  · exact fun eq => kept.1 (Option.some.inj eq).symm
  · exact fun eq => kept.1 (Option.some.inj eq).symm
  · exact fun eq => kept.2.1 (Option.some.inj eq).symm
  · exact fun eq => kept.2.2 (Option.some.inj eq).symm

def indexZero (s : CPU) := execute startIndex s

theorem index_zero (s : CPU) : indexZero s = (s.put 20#5 0#64).advance 2 := by
  simp [indexZero, startIndex, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem index_mem (s : CPU) : (indexZero s).mem = s.mem := by
  rw [index_zero]; rfl

theorem index_pc (s : CPU) : (indexZero s).pc = s.pc + 2#64 := by
  rw [index_zero, Crypto.RISCV64.pc_advance]; rfl

theorem index_reg (s : CPU) : (indexZero s).reg 20#5 = 0#64 := by
  rw [index_zero, reg_advance, reg_put]; rfl

theorem index_preserved (s : CPU) (r : Reg) (h : r ≠ 20#5) : (indexZero s).reg r = s.reg r := by
  rw [index_zero, reg_advance, reg_put, if_neg h]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

private theorem seed_change (before after : Arm64.Memory) (p : Addr)
    (valid : (⟨p, 32⟩ : Region).Valid) (written : after = writeLimbs before p oneWords) :
    MemoryChange before after (⟨p, 32⟩ : Region).Contains := by
  rw [written]
  exact write_scalar before p oneWords valid

private theorem seed_keeps_saved {base : Addr} (c : Invocation base) {a b : Arm64.Memory}
    (effect : MemoryChange a b (localPower c.cpu).Contains) (p : Addr)
    (whereSaved : (savedArea c.cpu).Contains p) : b.cells p = a.cells p :=
  effect.untouched p (fun h => saved_power_separate c p ⟨h, whereSaved⟩)

def startTrace (s : CPU) : List (List Access) :=
  let start := located (entered s)
  observations preludeOps s ++
    (observations (copyIterations 4) start ++ observations startIndex (seeded start))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem starting_loop {base : Addr} (c : Invocation base) :
    (startTrace c.cpu).length = 46 ∧
      Path base c.cpu (startTrace c.cpu) (indexZero (seeded (located (entered c.cpu)))) ∧
      LoopAt c (indexZero (seeded (located (entered c.cpu)))) 0 := by
  let enteredState := entered c.cpu
  let here := located enteredState
  let after := seeded here
  have before := enter_fields c.cpu
  have beforePC : enteredState.pc = base + 36#64 := before.pc.trans (by rw [c.pc])
  have found := locate_fields beforePC
  have startPC : here.pc = base + BitVec.ofNat 64 0x30 := by
    rw [show here.pc = _ from found.pc, beforePC, BitVec.add_assoc]
    rfl
  have source : here.reg 29#5 = (oneArea base).base := found.source
  have place : here.reg 30#5 = (localPower c.cpu).base := found.destination.trans before.stack
  have old := saved_memory c
  have locateMem : here.mem = enteredState.mem := found.memory
  have read : here.mem.canRead (here.reg 29#5) 32 = true := by
    rw [source, locateMem]
    have granted := caller_region_read c.cpu.mem (oneArea base) c.oneValid c.oneRead 0 32 (by change 32 ≤ 32; decide)
    exact old.readings _ _ (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using granted)
  have writing : here.mem.canWrite (here.reg 30#5) 32 = true := by
    rw [place, locateMem, old.writings]
    have granted := caller_region_write c.cpu.mem (localPower c.cpu) (power_valid c)
      (fun p h => c.stackWrite p (power_inside c p h)) 0 32 (by change 32 ≤ 32; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using granted
  have alignment : (localPower c.cpu).base.toNat % 8 = 0 := by have := aligned_frame c; omega
  have access := seed_grants here (source.symm ▸ c.oneAlign) (place.symm ▸ alignment) read writing
  obtain ⟨early, replay⟩ := prefix_replay c
  have prefixNative := Path.single (base := base) .shift replay
  have mid := prefixNative.keeps_code (c.code_rights .shift) (c.images .shift)
  obtain ⟨body, copy⟩ := seed_replay 4 here found.count (by decide) startPC mid.2 mid.1 access
  have copyNative : Path base here body after := Path.single .shift copy
  have afterImage := copyNative.keeps_code mid.1 mid.2
  have afterPC : after.pc = base + BitVec.ofNat 64 0x42 := by
    have stage := (copy_iterations 4 here (by decide) found.count).pc
    rw [if_neg (by decide : (4 : Nat) ≠ 0), startPC, BitVec.add_assoc] at stage
    exact stage
  obtain ⟨one, start⟩ := fragment_replay (ops := startIndex) (by decide +kernel) afterPC afterImage.2 afterImage.1 ⟨rfl, trivial⟩
  have finish : Path base after one (indexZero after) := Path.single .shift start
  have chain : Path base c.cpu (early ++ (body ++ one)) (indexZero after) :=
    prefixNative.append (copyNative.append finish)
  have memory : after.mem = writeLimbs here.mem (localPower c.cpu).base oneWords := by
    have apart : (oneArea base).Disjoint (localPower c.cpu) := fun p h =>
      c.separated p (Or.inr (Or.inr (Or.inl h.1))) (Or.inl (power_inside c p h.2))
    have readOne : readLimbs here.mem (oneArea base).base = oneWords := by
      have same : readLimbs enteredState.mem (oneArea base).base = readLimbs c.cpu.mem (oneArea base).base :=
        old.read_scalar c.oneValid (by decide : 32 ≤ 32) (fun p h => fun atSaved =>
          c.separated p (Or.inr (Or.inr (Or.inl h))) (Or.inl (saved_member c p atSaved)))
      exact (congrArg (fun mem => readLimbs mem (oneArea base).base) locateMem).trans (same.trans c.montgomeryOne)
    have effect := seed_memory here found.count
      (by rw [source]; exact c.oneValid) (by rw [place]; exact power_valid c)
      (by rw [source, place]; exact apart)
    rwa [place, source, readOne] at effect
  have finalMem := index_mem after
  have localChange : MemoryChange enteredState.mem (indexZero after).mem (localPower c.cpu).Contains := by
    have written : (indexZero after).mem = writeLimbs enteredState.mem (localPower c.cpu).base oneWords :=
      finalMem.trans (memory.trans (congrArg (fun mem => writeLimbs mem (localPower c.cpu).base oneWords) locateMem))
    exact seed_change enteredState.mem (indexZero after).mem (localPower c.cpu).base (power_valid c) written
  have ambient : MemoryChange c.cpu.mem (indexZero after).mem (scope base c.cpu c.n).exclusive :=
    (old.weaken (fun p h => Or.inl (saved_member c p h))).trans
      (localChange.weaken (fun p h => Or.inl (power_inside c p h)))
  have keep (r : Reg) (h : r = 2#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
      (indexZero after).reg r = enteredState.reg r := by
    have fromSeed : after.reg r = here.reg r := copy.keeps_register r (by
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)
    have locatedReg := locate_keeps enteredState r (by
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    have afterReg := index_preserved after r (by
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    exact afterReg.trans (fromSeed.trans locatedReg)
  have execAt i := chain.keeps_code (c.code_rights i) (c.images i)
  have traceExact : early ++ (body ++ one) = startTrace c.cpu :=
    congrArg₂ List.append replay.observations_eq
      (congrArg₂ List.append copy.observations_eq start.observations_eq)
  refine ⟨?_, traceExact ▸ chain, ?_⟩
  · rw [← traceExact, List.length_append, List.length_append, replay.event_count, copy.event_count, start.event_count]
    decide
  have countLoaded : enteredState.reg 18#5 = BitVec.ofNat 64 c.n := by
    refine before.count.trans (Eq.trans ?_ c.count)
    change enteredState.mem.read64 (countArea c.cpu).base = c.cpu.mem.read64 (countArea c.cpu).base
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro offset
    have here := Crypto.ARM64.Imported.caller_region_contains_offset
      (countArea c.cpu) c.countValid offset.val offset.isLt
    apply old.untouched
    intro changed
    exact c.separated _ (.inr (.inr (.inr (.inr here)))) (.inl (saved_member c _ changed))
  refine ⟨?_, (keep 2 (by decide)).trans before.stack, (keep 9 (by decide)).trans before.values,
    (keep 18 (by decide)).trans countLoaded, (keep 19 (by decide)).trans before.factor,
    index_reg after, Nat.zero_le _, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ambient, ?_,
    fun i => (execAt i).2, fun i => (execAt i).1⟩
  · exact (index_pc after).trans (by rw [afterPC, BitVec.add_assoc]; rfl)
  · rw [finalMem, memory, seed_readback, Fr.powNat_zero]
    decide +kernel
  · intro j _ h
    exact ((old.weaken (fun p hp => saved_member c p hp)).trans
      (localChange.weaken (fun p hp => power_inside c p hp))).read_scalar (scalar_valid c h)
      (by change 32 ≤ 32; decide) (fun p hp hs => c.stackValues p ⟨hs, scalar_inside c h p hp⟩)
  · exact seed_keeps_saved c localChange

end Crypto.Kzg.ShiftVals.RISCV64
