import Proofs.KzgRootsOfUnity.Qualified.X86PairedLoop

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.HMACSHA256.X86_64 (saveRegister)

private def powerFrame : List Instr :=
  saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩]

private theorem frame_public (slots : List (GPR × Nat)) {s t : Cpu} (frame : Val)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Crypto.X25519.Mul.X86_64.publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) s =
      Crypto.X25519.Mul.X86_64.publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, _, ([] : List DataAccess))] = [(t.rip, _, [])]
    rw [pc]
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, Crypto.X25519.Mul.X86_64.publicEvents, call_push_step _ _ ls, call_push_step _ _ lt]
    have head : (s.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : DataAccess)]) = _
      change _ = (t.rip, pushInstruction slot, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : DataAccess)])
      rw [pc, sp]
    have r := ih (s := saveRegister s slot) (t := saveRegister t slot) ls lt
      (by simp only [saveRegister, pc]) (by simp only [saveRegister, Regs.get_set_same, sp])
    exact congrArg₂ List.cons head r

theorem entry_events_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (enter ++ [bsr]) s = publicEvents (enter ++ [bsr]) t := by
  let args := [Crypto.Poly1305.X86_64.move .rbx .rsi,
    (⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩ : Instr)]
  have saved : publicEvents powerFrame s = publicEvents powerFrame t := by
    rw [publicEvents_regular (by decide +kernel), publicEvents_regular (by decide +kernel)]
    exact frame_public saveSlots 72 ls lt pc stack
  have shape : enter ++ [bsr] = (powerFrame ++ args) ++ [bsr] := rfl
  have body (u : Cpu) (live : u.ms = none) : execute (powerFrame ++ args) u = enteredState u :=
    entered_effect u live
  rw [shape]
  simp only [publicEvents_append, body _ ls, body _ lt, saved]
  have splitEffect (u : Cpu) (live : u.ms = none) : execute powerFrame u = afterRootFrame u := frame_effect u live
  rw [splitEffect _ ls, splitEffect _ lt]
  have argsObs (u : Cpu) (active : u.ms = none) : publicEvents args (afterRootFrame u) =
      [((afterRootFrame u).rip, Crypto.Poly1305.X86_64.move .rbx .rsi, []),
       ((afterRootFrame u).rip + 3#64, ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩,
        [⟨false, u.regs.get .rdi, 8⟩])] := by
    have activeFrame := (frame_live u).trans active
    have inputFrame := frame_register u .rdi (by decide)
    generalize afterRootFrame u = f at activeFrame inputFrame ⊢
    let mv := Crypto.Poly1305.X86_64.move .rbx .rsi
    let ld : Instr := ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩
    change [(f.rip, mv, (rootAccesses f mv).getD []),
      ((step mv f).rip, ld, (rootAccesses (step mv f) ld).getD [])] = _
    have obsMove : rootAccesses f mv = some [] := rfl
    have obsLoad (q : Cpu) : rootAccesses q ld = some [⟨false, q.regs.get .rdi, 8⟩] := by
      simp only [ld, rootAccesses, isPure, Bool.false_eq_true, if_false,
        Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
      change some [DataAccess.mk false (q.regs.get .rdi + 0#64 + 0#64) 8] = _
      simp only [BitVec.add_zero]
    rw [obsMove, obsLoad, show step mv f = _ from Crypto.Poly1305.X86_64.move_effect f .rbx .rsi activeFrame]
    simp only [Option.getD_some, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi), inputFrame]
    rfl
  rw [argsObs _ ls, argsObs _ lt, frame_pc, frame_pc, pc, input]
  change _ ++ [((afterRootFrame s).rip + 6#64, bsr, [])] = _ ++ [((afterRootFrame t).rip + 6#64, bsr, [])]
  rw [frame_pc, frame_pc, pc]

theorem loads_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : (execute exponentLoads s).ms = none) (lt : (execute exponentLoads t).ms = none) :
    publicEvents exponentLoads s = publicEvents exponentLoads t := by
  apply observe_linear (Rel := fun _ _ => True) trivial pc ls lt (by decide +kernel)
  intro i hit u v loc _ _ _
  simp only [exponentLoads, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact ⟨by
    change some [DataAccess.mk false (u.rip + 7#64 + _) 8] = some [DataAccess.mk false (v.rip + 7#64 + _) 8]
    rw [loc], trivial⟩

theorem shifts_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : (execute exponentShift s).ms = none) (lt : (execute exponentShift t).ms = none) :
    publicEvents exponentShift s = publicEvents exponentShift t := by
  apply pure_observe _ (by decide +kernel) pc ls lt
  intro op hit u
  simp only [exponentShift, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> rfl

theorem stores_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : (execute exponentStores s).ms = none) (lt : (execute exponentStores t).ms = none) :
    publicEvents exponentStores s = publicEvents exponentStores t := by
  apply observe_linear (Rel := fun u v => u.regs.get .rsp = v.regs.get .rsp) stack pc ls lt (by decide +kernel)
  intro i hit u v _ a b same
  simp only [exponentStores, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    · simp [rootAccesses, storeWord, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same]
    · rw [store_effect _ _ _ _ a, store_effect _ _ _ _ b]
      exact same

theorem generator_call_public {base : Val} {s t : Cpu} (pcS : s.rip = base + 0x56#64) (pcT : t.rip = base + 0x56#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) s =
      publicEvents (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) t := by
  have sa := generator_args pcS ls
  have ta := generator_args pcT lt
  have a : (execute prepareGenerator s).ms = none := sa ▸ ls
  have b : (execute prepareGenerator t).ms = none := ta ▸ lt
  have head := pure_observe (ops := prepareGenerator) (s := s) (t := t) (by
    intro i h u
    simp only [prepareGenerator, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl) (by decide) (pcS.trans pcT.symm) a b
  have frontPC : (execute prepareGenerator s).rip = (execute prepareGenerator t).rip := by
    rw [sa, ta]
  have frontSP : (execute prepareGenerator s).regs.get .rsp = (execute prepareGenerator t).regs.get .rsp := by
    rw [sa, ta]
    simpa (config := {decide := true}) [Regs.get_set_ne] using stack
  rw [publicEvents_append, publicEvents_append, head, call_events _ _ frontPC frontSP]

theorem preparation_public {base : Val} {s t : Cpu} {k : Nat}
    (a : ScopedInvocation base s (2 ^ k)) (b : ScopedInvocation base t (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi) :
    preparationEvents s = preparationEvents t := by
  have stage (u : Cpu) (c : ScopedInvocation base u (2 ^ k)) :
      let q := afterScan u
      let v := execute exponentLoads q
      let w := afterExponentShift v
      let z := execute exponentStores w
      q.rip = base + 0x18#64 ∧ v.rip = base + 0x34#64 ∧ v.ms = none ∧
        w.rip = base + 0x43#64 ∧ w.regs.get .rsp = locals u ∧ w.ms = none ∧
        z.rip = base + 0x56#64 ∧ z.regs.get .rsp = locals u ∧ z.ms = none := by
    dsimp only
    have scan := entered_scan c upper
    have load := load_exponent scan.rip scan.live
    have live : (execute exponentLoads (afterScan u)).ms = none := by rw [load]; exact scan.live
    have pos : (execute exponentLoads (afterScan u)).rip = base + 0x34#64 := by
      rw [load]
      change (afterScan u).rip + 28#64 = _
      rw [scan.rip, BitVec.add_assoc]
      rfl
    have counter : (execute exponentLoads (afterScan u)).regs.get .rcx = BitVec.ofNat 64 k := by
      rw [load]
      simpa [loadedExponent, Regs.get_set_ne] using scan.shift
    obtain ⟨_, _, _, _, shiftPC, _, shiftLive⟩ :=
      exponent_shift_words (execute exponentLoads (afterScan u)) k lower upper counter live
    have shiftPC' : (afterExponentShift (execute exponentLoads (afterScan u))).rip = base + 0x43#64 := by
      rw [shiftPC, pos, BitVec.add_assoc]
      rfl
    have sp : (afterExponentShift (execute exponentLoads (afterScan u))).regs.get .rsp = locals u := by
      rw [exponent_shift_keeps _ _ (by decide +kernel) k lower upper counter live, load]
      simpa [loadedExponent, Regs.get_set_ne] using scan.stack
    have store := store_exponent _ shiftLive
    refine ⟨scan.rip, pos, live, shiftPC', sp, shiftLive, ?_, ?_, ?_⟩
    · rw [store]
      change (afterExponentShift (execute exponentLoads (afterScan u))).rip + 19#64 = _
      rw [shiftPC', BitVec.add_assoc]
      rfl
    · rw [store]; exact sp
    · rw [store]; exact shiftLive
  obtain ⟨scanA, loadA, liveA, shiftA, spA, slA, storeA, afterA, activeA⟩ := stage s a
  obtain ⟨scanB, loadB, liveB, shiftB, spB, slB, storeB, afterB, activeB⟩ := stage t b
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  dsimp only [preparationEvents]
  rw [entry_events_public (a.pc.trans b.pc.symm) stack input a.live b.live,
    loads_public (scanA.trans scanB.symm) liveA liveB,
    shifts_public (loadA.trans loadB.symm) slA slB,
    stores_public (shiftA.trans shiftB.symm) (spA.trans (localSP.trans spB.symm)) activeA activeB,
    generator_call_public storeA storeB (afterA.trans (localSP.trans afterB.symm)) activeA activeB]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
