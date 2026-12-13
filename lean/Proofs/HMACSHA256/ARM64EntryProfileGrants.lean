import Proofs.HMACSHA256.ARM64EntryProfileResources
import Proofs.ARM64.SHALocality
import Proofs.HMACSHA256.ARM64EntryKeyPath

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference

set_option maxRecDepth 8192

private theorem grants_write_eq {a b : Arm64.Memory}
    (same : ∀ p, b.perm p = a.perm p) (p : Addr) (n : Nat) :
    b.canWrite p n = a.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, same, ih]

private theorem entry_instr_grants (i : Arm64.Instr) (s : Arm64.State) (allowed : hmacLocal i = true) :
    GrantsPreserved s.mem (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem := by
  simp only [hmacLocal, Bool.or_eq_true] at allowed
  rcases allowed with common | extra
  · exact ⟨grants_write_eq (permitted_preserves_permissions i common s),
      fun p n => local_readable i s p n common⟩
  · cases i <;> simp only [hmacExtra, Bool.false_eq_true] at extra
    all_goals exact GrantsPreserved.refl s.mem

theorem RoutineLocalSteps.entry_grants {p : Arm64.Program} {s out : Arm64.State} {trace}
    (run : RoutineLocalSteps p s trace out) : GrantsPreserved s.mem out.mem := by
  induction run with
  | nil => exact GrantsPreserved.refl _
  | step allowed _ _ _ _ ih => exact (entry_instr_grants _ _ allowed).trans ih

private theorem simd_write_readable (m : Arm64.Memory) (size : Arm64.SimdMemSize)
    (dst p : Addr) (v : BitVec 128) (n : Nat) (read : m.canRead p n = true) :
    (m.writeSimdSized size dst v).canRead p n = true := by
  cases size <;>
    simp only [Arm64.Memory.writeSimdSized, Arm64.Memory.write128, Arm64.Memory.write16]
  all_goals (repeat' first
    | apply canRead_write64
    | apply canRead_write32
    | apply canRead_write8)
  all_goals exact read

private theorem simd_write_regs_readable (size : Arm64.SimdMemSize) (regs : BitVec 5 → BitVec 128)
    (count : Nat) (first : BitVec 5) (m : Arm64.Memory) (dst p : Addr) (n : Nat)
    (read : m.canRead p n = true) :
    (Arm64.simdStoreRegs size regs count first dst m).canRead p n = true := by
  induction count generalizing first dst m with
  | zero => exact read
  | succ count ih =>
    unfold Arm64.simdStoreRegs
    apply ih
    exact simd_write_readable _ _ _ _ _ _ read

private theorem profile_simd_load_mem (size : Arm64.SimdMemSize) (m : Arm64.Memory) (n : Nat)
    (r : BitVec 5) (addr : Addr) (s : Arm64.State) :
    (Arm64.simdLoadRegs size m n r addr s).mem = s.mem := by
  induction n generalizing r addr s with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.simdLoadRegs, ih]
    rfl

private theorem profile_simd_pure (i : Arm64.Instr) (s : Arm64.State)
    (pure_ : Crypto.ARM64.SHA.isSimdPure i = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem = s.mem := by
  cases i <;> simp only [Crypto.ARM64.SHA.isSimdPure, Bool.false_eq_true] at pure_
  case cryptoSha2Reg =>
    simp only [Arm64.execInstWithSvc, Arm64.applySimdResult]
    repeat' split <;> rfl
  case cryptoSha3Reg =>
    simp only [Arm64.execInstWithSvc, Arm64.applySimdResult]
    repeat' split <;> rfl
  case simdThreeSame q u size rm opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at pure_
    obtain ⟨⟨⟨hq, hu⟩, hs⟩, op⟩ := pure_
    have hu' : u = false := by cases u <;> simp_all
    subst q u size
    rcases op with rfl | rfl <;> rfl
  case simdTwoRegMisc q u size opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pure_
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := pure_
    rfl

private theorem sha_eval (base : Addr) (i : Arm64.Instr) (s : Arm64.State)
    (allowed : Crypto.ARM64.SHA.localInstruction i = true) :
    (Crypto.ARM64.SHA.program base).evalInst i s = Arm64.execInstWithSvc Arm64.noSyscalls i s := by
  cases i <;> simp only [Crypto.ARM64.SHA.localInstruction, Crypto.ARM64.SHA.isSimdPure,
    Bool.false_eq_true] at allowed
  all_goals rfl

private theorem sha_instr_readable (i : Arm64.Instr) (s : Arm64.State)
    (allowed : Crypto.ARM64.SHA.localInstruction i = true) (p : Addr) (n : Nat)
    (read : s.mem.canRead p n = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.canRead p n = true := by
  by_cases pure_ : Crypto.ARM64.SHA.isSimdPure i = true
  · rw [profile_simd_pure i s pure_]
    exact read
  cases i <;> simp only [Crypto.ARM64.SHA.localInstruction, Bool.false_eq_true,
    Crypto.ARM64.SHA.isSimdPure, not_true_eq_false] at allowed pure_
  case neg.simdLdSt1Multi load q sz n r post rm dest =>
    simp only [Arm64.execInstWithSvc, Arm64.applySimdResult]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setStatus, Arm64.State.setMem,
      Arm64.State.writeReg64, profile_simd_load_mem]
    all_goals first | exact read | exact simd_write_regs_readable _ _ _ _ _ _ _ _ read
  all_goals first | exact local_readable _ s p n rfl read | exact False.elim (pure_ allowed)

private theorem sha_instr_grants (i : Arm64.Instr) (s : Arm64.State)
    (allowed : Crypto.ARM64.SHA.localInstruction i = true) :
    GrantsPreserved s.mem (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem :=
  ⟨grants_write_eq (Crypto.ARM64.SHA.instruction_preserves_permissions i allowed s),
    fun p n h => sha_instr_readable i s allowed p n h⟩

theorem profile_sha_grants {base : Addr} {s out : Arm64.State}
    {trace : List Crypto.ARM64.SHA.Event} {returned : Bool}
    (run : Crypto.ARM64.SHA.ObservedSteps base s out trace returned) :
    GrantsPreserved s.mem out.mem := by
  induction run with
  | done => exact GrantsPreserved.refl _
  | step _ _ local_ _ _ ih =>
    rw [sha_eval _ _ _ local_] at ih
    exact (sha_instr_grants _ _ local_).trans ih
  | ret _ _ local_ _ =>
    rw [sha_eval _ _ _ local_]
    exact sha_instr_grants _ _ local_

private theorem entry_key_sha_regs (os : KeyProfile.System) (fast : Bool) (base : Addr) (s : Arm64.State)
    (atCall : s.pc = base + 0x74#64) :
    let entered := relocatedKeyCall os fast base s
    entered.pc = relocatedKeyTarget os fast base ∧ entered.sp = s.sp ∧
      entered.readReg64 .x0 = s.readReg64 .x0 ∧ entered.readReg64 .x1 = s.readReg64 .x1 ∧
      entered.readReg64 .lr = base + 0x78#64 := by
  intro entered
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp [entered, relocatedKeyCall, atCall, BitVec.add_assoc]
  · simp (config := {decide := true}) [entered, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x0]
  · simp (config := {decide := true}) [entered, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x1]
  · simp (config := {decide := true}) [entered, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, atCall, BitVec.add_assoc]

open Crypto.Baseline (CallAccess)

theorem profile_entry_key_serial (fast : Bool) (os : KeyProfile.System) (base : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat)
    (authority : Crypto.Baseline.Authority)
    (caller : ProfileKeyCaller fast os base s.cpu input extent authority) :
    ∃ out events, ProfileSerialSteps fast os base s out input ∧
      ProfileSerialResult fast s out input ∧ GrantsPreserved s.cpu.mem out.cpu.mem ∧
      EntryKeyPath fast os base s input extent authority events out ∧
      (∀ e ∈ events, CallAccess (profileKeyScope fast os base s.cpu extent) (observedAccessEvent e)) := by
  by_cases short : input.bytes.size ≤ 64
  · obtain ⟨out, _, run, _, rfl, stack, pc, live, status, fpcr, platform, saved, bytes, frame⟩ :=
      profile_key_short_first_return fast os base s input extent authority caller short
    exact ⟨out, _, .inl ⟨short, run⟩, ⟨stack, pc, live, status, fpcr, saved, congrArg Prod.fst platform,
      (fun r _ _ => congrArg (fun p => p.2.1.read r) platform),
      congrArg (fun p => p.2.2.1) platform, congrArg (fun p => p.2.2.2) platform, bytes, frame⟩,
      run.entry_grants, .short short run, profile_key_short_owned fast os base _ _ input extent authority caller short run⟩
  · have long := Nat.lt_of_not_ge short
    cases fast with
    | false =>
      obtain ⟨tested, _, after, out, _, _, hash, pre, _, rfl, branch, stk, src, dst, loaded, rfl, sha, jump, hashRun,
        framed, post, _, rfl, stack, pc, live, status, fpcr, saved, x18, vectors, fpsr, tls, bytes, frame⟩ :=
        scalar_key_long_first_return os base s input extent authority caller long
      obtain ⟨startPC, startSp, startSrc, startDst, startLR⟩ := entry_key_sha_regs os false base tested branch
      have first := pre.append jump
      rw [stk] at first
      have preOwned := profile_key_long_prefix_owned false os base s.cpu tested input extent authority caller pre
      have blOwned := profile_key_bl_owned false os base s.cpu tested extent stk caller.keyValid jump
      have hashOwned := scalar_sha_borrowed os base s.cpu tested input extent authority caller stk src dst sha after.cpu hash hashRun
      have retOwned := profile_key_return_owned false os base s.cpu after.cpu out.cpu input extent authority caller post
      refine ⟨out, _, .inr ⟨long, tested, _, after, pre,
        fetched_relocated_key_call os false base tested branch sha.running loaded, framed, post⟩,
        ⟨stack, pc, live, status, fpcr, saved, x18, (fun r _ _ => congrArg (fun vf => vf.read r) vectors),
          fpsr, tls, bytes, frame⟩,
        pre.entry_grants.trans (hashRun.grants.trans post.entry_grants),
        .long (entered := ⟨relocatedKeyCall os false base tested, s.fpcr⟩) long first sha startPC
          (startSp.trans stk) (startSrc.trans src) (startDst.trans dst) startLR
          ⟨hashRun, framed.2.fpcr_preserved⟩ post, ?_⟩
      intro e member
      rcases List.mem_append.mp member with headPart | epilogue
      · rcases List.mem_append.mp headPart with firstHalf | hashMember
        · rcases List.mem_append.mp firstHalf with setup | invoke
          · exact preOwned e setup
          · obtain rfl := List.mem_singleton.mp invoke
            exact blOwned
        · exact hashOwned e hashMember
      · exact retOwned e epilogue
    | true =>
      obtain ⟨tested, entered, after, out, _, _, hash, pre, _, rfl, branch, stk, src, dst, loaded, rfl, sha, transfer,
        observed, _, framed, post, _, rfl, result⟩ :=
        accelerated_key_long_first_return os base s input extent authority caller long
      have jump := accelerated_key_bl_local os base tested branch sha.running loaded
      have first := pre.append jump
      rw [stk] at first
      obtain ⟨startPC, startSp, startSrc, startDst, startLR⟩ := entry_key_sha_regs os true base tested branch
      have preOwned := accelerated_key_long_prefix_owned os base s.cpu tested input extent authority caller pre
      have blOwned := accelerated_key_bl_owned os base s.cpu tested extent stk caller.keyValid jump
      have retOwned := accelerated_key_return_owned os base s.cpu after.cpu out.cpu input extent authority caller post
      have geometry := nested_scope os base s.cpu tested input extent authority caller stk src dst
      have directional := Crypto.ARM64.SHA.native_directional_trace sha observed
      refine ⟨out, _, .inr ⟨long, tested, _, after, pre, transfer, ⟨hash, framed⟩, post⟩, result,
        pre.entry_grants.trans ((profile_sha_grants observed).trans post.entry_grants),
        .long (entered := ⟨relocatedKeyCall os true base tested, s.fpcr⟩) long first sha startPC
          (startSp.trans stk) (startSrc.trans src) (startDst.trans dst) startLR
          ⟨hash, framed, observed, rfl⟩ post, ?_⟩
      intro e member
      rcases List.mem_append.mp member with headPart | epilogue
      · rcases List.mem_append.mp headPart with firstHalf | hashMember
        · rcases List.mem_append.mp firstHalf with setup | invoke
          · exact preOwned e setup
          · obtain rfl := List.mem_singleton.mp invoke
            exact blOwned
        · obtain ⟨event, found, rfl⟩ := List.mem_map.mp hashMember
          exact lift_sha_access (Crypto.ARM64.SHA.directional_call_access sha directional found) geometry.1 geometry.2
      · exact retOwned e epilogue

end Crypto.HMACSHA256.ARM64
