import Proofs.AES128CTR.X86RawLoop
import Proofs.AES128CTR.X86SubWordReplay
import Proofs.AES128CTR.X86ExpandInitial

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.X86_64 (AccessForm dataAccesses operandAccess)

private def rotateSubWordCode : List Instr := [expandRotate] ++ clearSubWordCode ++ [storeSubWord]

set_option maxRecDepth 8192 in
theorem raw_fragments_checked :
    checkFragment .expand 0x34 [expandPrev, expandTest, expandSkip] = true ∧
    checkFragment .expand 0x46 rotateSubWordCode = true ∧
    checkFragment .expand 0xe0 applyRoundConstantCode = true ∧
    checkFragment .expand 0xf3 ([expandXor, expandStore] ++ expandWordLatch) = true := by
  decide +kernel

structure ExpandWordPermissions (base : Val) (a : Authority) (s : Cpu) (n : Fin 40) : Prop where
  rawRead : ∀ i : Fin 44, DataPermitted a ⟨false, rawWordAddress s i.val, 4⟩
  rawWrite : ∀ i : Fin 44, DataPermitted a ⟨true, rawWordAddress s i.val, 4⟩
  subword : SubWordPermissions base a s
  subwordRead : DataPermitted a ⟨false, subWordBuffer s, 4⟩
  subwordWrite : DataPermitted a ⟨true, subWordBuffer s, 4⟩
  roundConstant : rotateExpansionWord n → DataPermitted a ⟨false, s.regs.get .r13, 1⟩

private theorem clear_data (a : Authority) (s : Cpu) (lanes : List (Fin 8)) (live : s.ms = none)
    (perms : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (subWordBuffer s) i, 8⟩)
    (low : DataPermitted a ⟨true, subWordBuffer s, 4⟩) :
    DataGrants a (lanes.map clearSubWordLane ++ [storeSubWord]) s := by
  induction lanes generalizing s with
  | nil =>
    refine ⟨⟨[⟨true, subWordBuffer s, 4⟩], ?_, ?_⟩, True.intro⟩
    · simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, storeSubWord, subWordBuffer,
        dataAccesses, operandAccess, Ea.addr, Ea.offset, BitVec.add_comm]
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      exact low
  | cons i rest ih =>
    have keep : subWordBuffer (step (clearSubWordLane i) s) = subWordBuffer s := by
      rw [clear_subword_step s i live]
      rfl
    have running : (step (clearSubWordLane i) s).ms = none := by rw [clear_subword_step s i live]; exact live
    refine ⟨⟨[⟨true, laneAddress (subWordBuffer s) i, 8⟩], ?_, ?_⟩,
      ih _ running (fun j => by rw [keep]; exact perms j) (by rw [keep]; exact low)⟩
    · unfold clearSubWordLane
      simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        laneAddress, subWordBuffer, BitVec.add_comm]
      change s.regs.get .rsp + BitVec.ofNat 64 (176 + 8 * i.val) =
        BitVec.ofNat 64 (8 * i.val) + (176#64 + s.regs.get .rsp)
      rw [BitVec.ofNat_add]
      ac_rfl
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      exact perms i

private theorem rotate_code (s : Cpu) : execute rotateSubWordCode s = rotateSubWordEntry s := by
  unfold rotateSubWordCode
  rw [execute_append]
  change execute (clearSubWordCode ++ [storeSubWord]) (step expandRotate s) = _
  rw [execute_append]
  rfl

def rotateSubWordEvents (s : Cpu) : List Crypto.X86_64.Event :=
  observations rotateSubWordCode s ++ subWordEvents (rotateSubWordEntry s)

def prepareExpandEvents (s : Cpu) (n : Fin 40) : List Crypto.X86_64.Event :=
  let loaded := expandReadAndTest s
  observations [expandPrev, expandTest, expandSkip] s ++
    if rotateExpansionWord n then rotateSubWordEvents loaded ++ observations applyRoundConstantCode (executeRotateSubWord loaded) else []

def expandWordEvents (s : Cpu) (n : Fin 40) : List Crypto.X86_64.Event :=
  prepareExpandEvents s n ++ observations ([expandXor, expandStore] ++ expandWordLatch) (prepareExpandWord s n)

def rawExpansionEvents (s : Cpu) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => rawExpansionEvents s n ++
    if h : n < 40 then expandWordEvents (runRawExpansion s n) ⟨n, h⟩ else []

set_option maxRecDepth 8192 in
private theorem rotate_observed (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x46)
    (access : SubWordAccess base (rotateSubWordEntry s)) (perms : SubWordPermissions base a s)
    (write : DataPermitted a ⟨true, subWordBuffer s, 4⟩) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (rotateSubWordEvents s) (executeRotateSubWord s) ∧ (rotateSubWordEvents s).length ≤ 10 + subWordBudget := by
  let turned := step expandRotate s
  let ready := rotateSubWordEntry s
  obtain ⟨regs, _, active, _⟩ := expand_rotate_effect s live
  have ptr : subWordBuffer turned = subWordBuffer s := by
    unfold subWordBuffer
    rw [show turned.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r14 ≠ .rsp)]
  have grants : DataGrants a rotateSubWordCode s := by
    refine ⟨⟨[], rfl, by simp⟩, clear_data a turned (List.finRange 8) active ?_ (by rw [ptr]; exact write)⟩
    intro i
    rw [laneAddress, ptr]
    exact perms.dataWrite _ (by have := i.isLt; omega)
  obtain ⟨_, keep, running, cursor, _⟩ := rotate_subword_entry_effect s live
  have opened := fragment_observed raw_fragments_checked.2.1 (pc.trans (expand_at base _))
    code entry grants (by rw [rotate_code]; exact running)
  rw [rotate_code] at opened
  have next : ready.rip = expandPC base 0xb2 := by
    rw [cursor, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  obtain ⟨ran, tailSize⟩ := subword_observed base a ready running next access (perms.transport (keep .rsp (by decide)))
    (opened.keeps_code entry code) entry
  exact ⟨opened.append ran, by
    simp only [rotateSubWordEvents, List.length_append, observations_length, show rotateSubWordCode.length = 10 by decide +kernel]
    exact Nat.add_le_add_left tailSize 10⟩

private theorem prior_word_data (a : Authority) (s : Cpu)
    (grant : DataPermitted a ⟨false, expandWordAddress s (-4#64), 4⟩) :
    DataGrants a [expandPrev, expandTest, expandSkip] s := by
  refine ⟨⟨[⟨false, expandWordAddress s (-4#64), 4⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · rfl
  · intro access member
    obtain rfl := List.mem_singleton.mp member
    exact grant

private theorem rcon_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (word : DataPermitted a ⟨false, subWordBuffer s, 4⟩)
    (constant : DataPermitted a ⟨false, s.regs.get .r13, 1⟩) :
    DataGrants a applyRoundConstantCode s := by
  refine ⟨⟨[⟨false, subWordBuffer s, 4⟩], ?_, ?_⟩,
    ⟨[⟨false, s.regs.get .r13, 1⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · simp [ctrAccesses, readSubWord, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, subWordBuffer, BitVec.add_comm]
  · intro access member
    obtain rfl := List.mem_singleton.mp member
    exact word
  · change ctrAccesses (step readSubWord s) readRoundConstant = _
    rw [read_subword_effect s live]
    simp (config := {decide := true}) [ctrAccesses, readRoundConstant, Crypto.HMACSHA256.X86_64.localAccesses,
      dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne]
  · intro access member
    obtain rfl := List.mem_singleton.mp member
    exact constant

private theorem append_word_data (a : Authority) (s : Cpu)
    (source : DataPermitted a ⟨false, expandWordAddress s (-16#64), 4⟩)
    (target : DataPermitted a ⟨true, expandWordAddress s 0#64, 4⟩) :
    DataGrants a ([expandXor, expandStore] ++ expandWordLatch) s := by
  apply (data_grants_append _ _ _ _).mpr
  refine ⟨?_, ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩⟩
  apply DataGrants.of_fixed _ _ [.rsp, .r12] (by decide +kernel)
  intro op here f found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · have mem : f ∈ [⟨false, {base := some .rsp, index := some .r12, scale := .s4, disp := -16}, 4⟩] := found
    obtain rfl := List.mem_singleton.mp mem
    exact source
  · have mem : f ∈ [⟨true, {base := some .rsp, index := some .r12, scale := .s4}, 4⟩] := found
    obtain rfl := List.mem_singleton.mp mem
    exact target

private theorem load_word_code (s : Cpu) :
    execute [expandPrev, expandTest, expandSkip] s = expandReadAndTest s := rfl

attribute [local irreducible] executeRotateSubWord expandReadAndTest

set_option maxRecDepth 8192 in
private theorem prepare_word_observed (base : Val) (a : Authority) (s : Cpu) (n : Fin 40)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x34) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (access : ExpandWordAccess base s n) (perms : ExpandWordPermissions base a s n)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (prepareExpandEvents s n) (prepareExpandWord s n) ∧
      (prepareExpandEvents s n).length ≤ 3 + (if rotateExpansionWord n then 14 + subWordBudget else 0) := by
  obtain ⟨_, keep, _, active, cursor⟩ := expand_read_and_test_effect base s n live pc index access.skip
  have earlier : DataPermitted a ⟨false, expandWordAddress s (-4#64), 4⟩ := by
    rw [(expand_word_addresses s n index).1]
    exact perms.rawRead ⟨n.val + 3, by have := n.isLt; omega⟩
  have ran := fragment_observed raw_fragments_checked.1 (pc.trans (expand_at base _))
    code entry (prior_word_data a s earlier) (by rw [load_word_code]; exact active)
  rw [load_word_code] at ran
  have shape := access.transform
  have loadedCode := ran.keeps_code entry code
  unfold prepareExpandWord prepareExpandEvents
  dsimp only
  generalize expandReadAndTest s = loaded at ran keep active cursor shape loadedCode ⊢
  by_cases rotates : rotateExpansionWord n
  · have next : loaded.rip = expandPC base 0x46 := by
      rw [cursor, if_pos (show n.val % 4 = 0 from rotates)]
    have sp : loaded.regs.get .rsp = s.regs.get .rsp := keep .rsp (by decide)
    obtain ⟨substituted, midSize⟩ := rotate_observed base a loaded active next (shape rotates)
      (perms.subword.transport sp) (by
        rw [show subWordBuffer loaded = subWordBuffer s from congrArg (· + 176#64) sp]
        exact perms.subwordWrite) loadedCode entry
    have front := ran.append substituted
    obtain ⟨_, stack, kept, ret, running, _⟩ := rotate_subword_effect base loaded active next (shape rotates)
    have buffer : subWordBuffer (executeRotateSubWord loaded) = subWordBuffer s := congrArg (· + 176#64) (stack.trans sp)
    have rcon : (executeRotateSubWord loaded).regs.get .r13 = s.regs.get .r13 :=
      (kept .r13 (Or.inr (Or.inr (Or.inr rfl)))).trans (keep .r13 (by decide))
    have arrived := front.keeps_code entry code
    simp only [if_pos rotates]
    generalize executeRotateSubWord loaded = transformed at front ret running buffer rcon arrived ⊢
    have rights := rcon_data a transformed running (by rw [buffer]; exact perms.subwordRead)
      (by rw [rcon]; exact perms.roundConstant rotates)
    have finished := fragment_observed raw_fragments_checked.2.2.1 (ret.trans (expand_at base _))
      arrived entry rights (apply_round_constant_effect transformed running).2.2.2.2.2
    rw [← List.append_assoc]
    exact ⟨front.append finished, by
      simp only [List.length_append, observations_length,
        show [expandPrev, expandTest, expandSkip].length = 3 from rfl,
        show applyRoundConstantCode.length = 4 from rfl]
      omega⟩
  · simp only [if_neg rotates, List.append_nil, Nat.add_zero]
    exact ⟨ran, by rw [observations_length]; decide⟩

set_option maxRecDepth 8192 in
theorem expand_word_observed (base : Val) (a : Authority) (s : Cpu) (n : Fin 40)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x34) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (access : ExpandWordAccess base s n) (perms : ExpandWordPermissions base a s n)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (expandWordEvents s n) (executeExpandWord s n) ∧
      (expandWordEvents s n).length ≤ 22 + subWordBudget := by
  let ready := prepareExpandWord s n
  obtain ⟨began, headSize⟩ := prepare_word_observed base a s n live pc index access perms code entry
  obtain ⟨pre, next⟩ := prepare_expand_word_effect base s n live pc index access
  obtain ⟨_, source, target⟩ := expand_word_addresses ready n (pre.index.trans index)
  have same (i : Nat) : rawWordAddress ready i = rawWordAddress s i := by
    unfold rawWordAddress
    rw [pre.stack]
  have grants := append_word_data a ready
    (by rw [source, same]; exact perms.rawRead ⟨n.val, by have := n.isLt; omega⟩)
    (by rw [target, same]; exact perms.rawWrite ⟨n.val + 4, by have := n.isLt; omega⟩)
  have appendCode : execute ([expandXor, expandStore] ++ expandWordLatch) ready = executeExpandWord s n := by
    rw [execute_append]
    rfl
  have alive := (expand_word_effect base s n live pc index access).1.status
  have done := fragment_observed raw_fragments_checked.2.2.2 (next.trans (expand_at base _))
    (began.keeps_code entry code) entry grants (by rw [appendCode]; exact alive)
  rw [appendCode] at done
  exact ⟨began.append done, by
    simp only [expandWordEvents, List.length_append, observations_length,
      show ([expandXor, expandStore] ++ expandWordLatch).length = 5 from rfl]
    split at headSize <;> omega⟩

structure RawExpansionPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  rawRead : ∀ i : Fin 44, DataPermitted a ⟨false, rawWordAddress s i.val, 4⟩
  rawWrite : ∀ i : Fin 44, DataPermitted a ⟨true, rawWordAddress s i.val, 4⟩
  subword : SubWordPermissions base a s
  subwordRead : DataPermitted a ⟨false, subWordBuffer s, 4⟩
  subwordWrite : DataPermitted a ⟨true, subWordBuffer s, 4⟩
  roundConstants : ∀ r : Fin 10, DataPermitted a ⟨false, s.regs.get .r13 + BitVec.ofNat 64 r.val, 1⟩

attribute [local irreducible] executeExpandWord

set_option maxRecDepth 8192 in
theorem raw_expansion_observed (base : Val) (a : Authority) (s : Cpu) (key : AES128Key) (n : Nat) (bound : n ≤ 40)
    (pc : s.rip = expandPC base 0x34) (live : s.ms = none) (index : s.regs.get .r12 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (access : RawExpansionAccess base s n)
    (perms : RawExpansionPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (rawExpansionEvents s n) (runRawExpansion s n) ∧
      (rawExpansionEvents s n).length ≤ n * (22 + subWordBudget) := by
  induction n with
  | zero => exact ⟨.nil s, by simp [rawExpansionEvents]⟩
  | succ n ih =>
    let i : Fin 40 := ⟨n, by omega⟩
    let prior := runRawExpansion s n
    have old : RawExpansionAccess base s n := fun j h => access j (by omega)
    obtain ⟨began, headSize⟩ := ih (by omega) old
    have phase := raw_expansion_effect base s key n (by omega) pc live index initial constants old
    have onLoop : prior.rip = expandPC base 0x34 := by
      rw [phase.pc, if_pos (show n < 40 by omega)]
    have stack := phase.stack
    have ptr : subWordBuffer prior = subWordBuffer s := congrArg (· + 176#64) stack
    have raw (j : Nat) : rawWordAddress prior j = rawWordAddress s j := by
      unfold rawWordAddress
      rw [stack]
    have rights : ExpandWordPermissions base a prior i := by
      refine ⟨fun j => by rw [raw]; exact perms.rawRead j,
        fun j => by rw [raw]; exact perms.rawWrite j,
        perms.subword.transport stack,
        by rw [ptr]; exact perms.subwordRead,
        by rw [ptr]; exact perms.subwordWrite, ?_⟩
      intro rotates
      have divides : n % 4 = 0 := rotates
      have inside : (n + 3) / 4 < 10 := by omega
      rw [phase.roundConstant]
      exact perms.roundConstants ⟨_, inside⟩
    obtain ⟨wrote, tailSize⟩ := expand_word_observed base a prior i phase.running onLoop phase.cursor
      (access i (Nat.lt_succ_self n)) rights (began.keeps_code entry code) entry
    rw [runRawExpansion, rawExpansionEvents, dif_pos i.isLt, dif_pos i.isLt]
    dsimp only [prior, i] at tailSize
    exact ⟨began.append wrote, by rw [List.length_append, Nat.succ_mul]; omega⟩

theorem raw_expansion_native (base : Val) (a : Authority) (s : Cpu) (key : AES128Key) (n : Nat) (bound : n ≤ 40)
    (pc : s.rip = expandPC base 0x34) (live : s.ms = none) (index : s.regs.get .r12 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (access : RawExpansionAccess base s n)
    (perms : RawExpansionPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runRawExpansion s n) ∧ events.length ≤ n * (22 + subWordBudget) :=
  ⟨_, raw_expansion_observed base a s key n bound pc live index initial constants access perms code entry⟩

set_option maxRecDepth 8192 in
private theorem rotate_public (base : Val) {s t : Cpu} (pc : s.rip = expandPC base 0x46)
    (cursor : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (a : SubWordAccess base (rotateSubWordEntry s)) (b : SubWordAccess base (rotateSubWordEntry t)) :
    rotateSubWordEvents s = rotateSubWordEvents t := by
  let tail := clearSubWordCode ++ [storeSubWord]
  let left := step expandRotate s
  let right := step expandRotate t
  have head : observations [expandRotate] s = observations [expandRotate] t := by
    change [(s.rip, expandRotate, [])] = [(t.rip, expandRotate, [])]
    rw [cursor]
  obtain ⟨regsS, _, _, locS⟩ := expand_rotate_effect s liveS
  obtain ⟨regsT, _, _, locT⟩ := expand_rotate_effect t liveT
  have state : PublicRegisters [.rsp] left right := by
    refine ⟨by rw [show left.rip = _ from locS, show right.rip = _ from locT, cursor], ?_⟩
    intro r member
    rw [List.mem_singleton.mp member, show left.regs = _ from regsS, show right.regs = _ from regsT,
      Regs.get_set_ne _ _ _ _ (by decide : .r14 ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : .r14 ≠ GPR.rsp)]
    exact stack
  obtain ⟨_, keptS, readyS, posS, _⟩ := rotate_subword_entry_effect s liveS
  obtain ⟨_, keptT, readyT, posT, _⟩ := rotate_subword_entry_effect t liveT
  have restS : (execute tail left).ms = none := by
    change (execute rotateSubWordCode s).ms = none
    rw [rotate_code]; exact readyS
  have restT : (execute tail right).ms = none := by
    change (execute rotateSubWordCode t).ms = none
    rw [rotate_code]; exact readyT
  have flow := (public_fragment (ops := tail) state (by decide +kernel) restS restT).1
  have staged : observations rotateSubWordCode s = observations rotateSubWordCode t := by
    change observations ([expandRotate] ++ tail) s = observations ([expandRotate] ++ tail) t
    rw [observations_append, observations_append, head]
    exact congrArg (_ ++ ·) flow
  have next : (rotateSubWordEntry s).rip = expandPC base 0xb2 := by
    rw [posS, pc, expandPC, expandPC, BitVec.add_assoc]; rfl
  have dest : (rotateSubWordEntry s).rip = (rotateSubWordEntry t).rip := by rw [posS, posT, cursor]
  have sub := subword_public_trace base dest ((keptS .rsp (by decide)).trans (stack.trans (keptT .rsp (by decide)).symm))
    readyS readyT next a b
  exact congrArg₂ List.append staged sub

private theorem replacement_public {s t : Cpu} (same : PublicRegisters [.rsp, .r13] s t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations applyRoundConstantCode s = observations applyRoundConstantCode t := by
  let left := step readSubWord s
  let right := step readSubWord t
  let afterS := step readRoundConstant left
  let afterT := step readRoundConstant right
  have readS := read_subword_effect s liveS
  have readT := read_subword_effect t liveT
  have runS : left.ms = none := (congrArg Cpu.ms readS).trans liveS
  have runT : right.ms = none := (congrArg Cpu.ms readT).trans liveT
  obtain ⟨first, mid⟩ := public_fragment (ops := [readSubWord]) same (by decide +kernel) runS runT
  have constant := public_accesses mid readRoundConstant (operation_checked (by decide +kernel)) (by decide +kernel)
  have second : observations [readRoundConstant] left = observations [readRoundConstant] right := by
    have atLeft : left.rip = right.rip := mid.pc
    have access : ctrAccesses left readRoundConstant = ctrAccesses right readRoundConstant := constant
    simp only [observations, atLeft, access]
  have cursor : afterS.rip = afterT.rip := by
    rw [show afterS = _ from read_round_constant_effect left runS, show afterT = _ from read_round_constant_effect right runT]
    exact congrArg (· + 5#64) mid.pc
  let tail := [nextRoundConstant, xorRoundConstant]
  have finishS : (execute tail afterS).ms = none := (apply_round_constant_effect s liveS).2.2.2.2.2
  have finishT : (execute tail afterT).ms = none := (apply_round_constant_effect t liveT).2.2.2.2.2
  have endTrace := (public_fragment (ops := tail) (known := []) ⟨cursor, by simp⟩ (by decide +kernel) finishS finishT).1
  change observations ([readSubWord] ++ ([readRoundConstant] ++ tail)) s =
    observations ([readSubWord] ++ ([readRoundConstant] ++ tail)) t
  simp only [observations_append]
  exact congrArg₂ List.append first (congrArg₂ List.append second endTrace)

def rawPublicRegisters : List GPR := [.rsp, .r12, .r13]

set_option maxRecDepth 8192 in
private theorem expand_word_public (base : Val) (n : Fin 40) {s t : Cpu} (same : PublicRegisters rawPublicRegisters s t)
    (pc : s.rip = expandPC base 0x34) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (liveS : s.ms = none) (liveT : t.ms = none) (a : ExpandWordAccess base s n) (b : ExpandWordAccess base t n) :
    expandWordEvents s n = expandWordEvents t n := by
  let left := expandReadAndTest s
  let right := expandReadAndTest t
  have pcT := same.pc.symm.trans pc
  have indexT := (same.values .r12 (by simp [rawPublicRegisters])).symm.trans index
  have sp := same.values .rsp (by simp [rawPublicRegisters])
  have constants := same.values .r13 (by simp [rawPublicRegisters])
  obtain ⟨_, keepS, _, goS, branchS⟩ := expand_read_and_test_effect base s n liveS pc index a.skip
  obtain ⟨_, keepT, _, goT, branchT⟩ := expand_read_and_test_effect base t n liveT pcT indexT b.skip
  have prevS : (execute [expandPrev] s).ms = none := (congrArg Cpu.ms (expand_prev_effect s liveS)).trans liveS
  have prevT : (execute [expandPrev] t).ms = none := (congrArg Cpu.ms (expand_prev_effect t liveT)).trans liveT
  obtain ⟨prev, cursor⟩ := public_fragment (ops := [expandPrev]) same (by decide +kernel) prevS prevT
  have tests : observations [expandTest, expandSkip] (step expandPrev s) = observations [expandTest, expandSkip] (step expandPrev t) :=
    public_final_instruction_of_live (known := []) (ops := [expandTest]) ⟨cursor.pc, by simp⟩ (by decide +kernel)
      (by simpa only [expandReadAndTest] using goS) (by simpa only [expandReadAndTest] using goT) (fun _ => rfl)
  have load : observations [expandPrev, expandTest, expandSkip] s = observations [expandPrev, expandTest, expandSkip] t := by
    change observations ([expandPrev] ++ [expandTest, expandSkip]) s = observations ([expandPrev] ++ [expandTest, expandSkip]) t
    rw [observations_append, observations_append]
    exact congrArg₂ List.append prev tests
  have prepare : prepareExpandEvents s n = prepareExpandEvents t n := by
    unfold prepareExpandEvents
    dsimp only
    rw [load]
    by_cases rotates : rotateExpansionWord n
    · rw [if_pos rotates, if_pos rotates]
      have next : left.rip = expandPC base 0x46 := by rw [show left.rip = _ from branchS, if_pos (show n.val % 4 = 0 from rotates)]
      have nextT : right.rip = expandPC base 0x46 := by rw [show right.rip = _ from branchT, if_pos (show n.val % 4 = 0 from rotates)]
      have stack : left.regs.get .rsp = right.regs.get .rsp :=
        (keepS .rsp (by decide)).trans (sp.trans (keepT .rsp (by decide)).symm)
      have transformed := rotate_public base next (next.trans nextT.symm) stack goS goT (a.transform rotates) (b.transform rotates)
      obtain ⟨_, stackS, savedS, retS, activeS, _⟩ := rotate_subword_effect base left goS next (a.transform rotates)
      obtain ⟨_, stackT, savedT, retT, activeT, _⟩ := rotate_subword_effect base right goT nextT (b.transform rotates)
      have ready : PublicRegisters [.rsp, .r13] (executeRotateSubWord left) (executeRotateSubWord right) := by
        refine ⟨retS.trans retT.symm, ?_⟩
        intro r member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact stackS.trans (stack.trans stackT.symm)
        · exact (savedS .r13 (Or.inr (Or.inr (Or.inr rfl)))).trans ((keepS .r13 (by decide)).trans
            (constants.trans ((keepT .r13 (by decide)).symm.trans (savedT .r13 (Or.inr (Or.inr (Or.inr rfl)))).symm)))
      have roundConstant := replacement_public ready activeS activeT
      rw [show rotateSubWordEvents (expandReadAndTest s) = rotateSubWordEvents (expandReadAndTest t) from transformed]
      exact congrArg (fun es => _ ++ (_ ++ es)) roundConstant
    · simp only [if_neg rotates]
  obtain ⟨preS, nextS⟩ := prepare_expand_word_effect base s n liveS pc index a
  obtain ⟨preT, nextT⟩ := prepare_expand_word_effect base t n liveT pcT indexT b
  have ready : PublicRegisters [.rsp, .r12] (prepareExpandWord s n) (prepareExpandWord t n) := by
    refine ⟨nextS.trans nextT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact preS.stack.trans (sp.trans preT.stack.symm)
    · exact preS.index.trans ((same.values .r12 (by simp [rawPublicRegisters])).trans preT.index.symm)
  have appS := (expand_append_effect (prepareExpandWord s n) preS.live).2.2.2
  have appT := (expand_append_effect (prepareExpandWord t n) preT.live).2.2.2
  obtain ⟨appended, finish⟩ := public_fragment (ops := [expandXor, expandStore]) ready (by decide +kernel) appS appT
  have latch : observations expandWordLatch (appendExpandWord (prepareExpandWord s n)) =
      observations expandWordLatch (appendExpandWord (prepareExpandWord t n)) := by
    have left := (expand_word_effect base s n liveS pc index a).1.status
    have right := (expand_word_effect base t n liveT pcT indexT b).1.status
    exact public_final_instruction_of_live (known := []) (ops := expandWordLatch.take 2)
      ⟨finish.pc, by simp⟩ (by decide +kernel)
      (by simpa only [executeExpandWord] using left) (by simpa only [executeExpandWord] using right) (fun _ => rfl)
  unfold expandWordEvents
  rw [observations_append, observations_append]
  exact congrArg₂ List.append prepare (congrArg₂ List.append appended latch)

set_option maxRecDepth 8192 in
theorem raw_expansion_public_trace (base : Val) (keyS keyT : AES128Key) (n : Nat) (fits : n ≤ 40) {s t : Cpu}
    (same : PublicRegisters rawPublicRegisters s t) (pc : s.rip = expandPC base 0x34)
    (liveS : s.ms = none) (liveT : t.ms = none) (index : s.regs.get .r12 = 4#64)
    (initialS : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords keyS).getD i.val 0)
    (initialT : ∀ i : Fin 44, i.val < 4 → rawWord t i.val = (initialWords keyT).getD i.val 0)
    (constantsS : ExpansionConstants s) (constantsT : ExpansionConstants t)
    (a : RawExpansionAccess base s n) (b : RawExpansionAccess base t n) :
    rawExpansionEvents s n = rawExpansionEvents t n := by
  have pcT := same.pc.symm.trans pc
  have indexT := (same.values .r12 (by simp [rawPublicRegisters])).symm.trans index
  induction n with
  | zero => rfl
  | succ n ih =>
    have room : n < 40 := by omega
    have lower : n ≤ 40 := by omega
    let index : Fin 40 := ⟨n, room⟩
    have oldS : RawExpansionAccess base s n := fun i h => a i (by omega)
    have oldT : RawExpansionAccess base t n := fun i h => b i (by omega)
    have left := raw_expansion_effect base s keyS n lower pc liveS ‹s.regs.get .r12 = 4#64› initialS constantsS oldS
    have right := raw_expansion_effect base t keyT n lower pcT liveT indexT initialT constantsT oldT
    have paired : PublicRegisters rawPublicRegisters (runRawExpansion s n) (runRawExpansion t n) := by
      refine ⟨left.pc.trans right.pc.symm, ?_⟩
      intro r member
      simp only [rawPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [left.stack, right.stack, same.values .rsp (by simp [rawPublicRegisters])]
      · exact left.cursor.trans right.cursor.symm
      · rw [left.roundConstant, right.roundConstant, same.values .r13 (by simp [rawPublicRegisters])]
    have atWord : (runRawExpansion s n).rip = expandPC base 0x34 := by rw [left.pc, if_pos room]
    have step := expand_word_public base index paired atWord left.cursor left.running right.running
      (a index (Nat.lt_succ_self n)) (b index (Nat.lt_succ_self n))
    simp only [rawExpansionEvents, dif_pos room]
    exact congrArg₂ List.append (ih lower oldS oldT) step

end Crypto.AES128CTR.X86_64
