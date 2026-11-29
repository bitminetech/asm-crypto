import Proofs.Keccak256.ARM64Round
import Proofs.Keccak256.LaneRotate
import Proofs.ARM64.ImportedSchedule

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

def readWord (frame : Address) (cpu : Arm64.State) : Location → UInt64
  | .stack i => UInt64.ofBitVec (cpu.mem.read64 (wordAddress frame i))
  | .register i => UInt64.ofBitVec (cpu.readReg64 (.gpr (BitVec.ofNat 5 i)))

def validLocation : Location → Prop
  | .stack i => i < 50
  | .register i => i < 31

@[simp] theorem readWord_advance (frame : Address) (cpu : Arm64.State) (loc : Location) :
    readWord frame cpu.advancePC loc = readWord frame cpu loc := by
  cases loc <;> simp [readWord]

theorem readWord_writeRegister (frame : Address) (cpu : Arm64.State) {dst : BitVec 5}
    (general : dst ≠ 31#5) (value : Address) (loc : Location) (valid : validLocation loc) :
    readWord frame (cpu.writeReg64 (.gpr dst) value) loc =
      replace (readWord frame cpu) (.register dst.toNat) (UInt64.ofBitVec value) loc := by
  cases loc with
  | stack i => rfl
  | register i =>
    have bound : i < 31 := valid
    have nat : (BitVec.ofNat 5 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have general' : BitVec.ofNat 5 i ≠ 31#5 := by
      intro eq
      have same := congrArg BitVec.toNat eq
      change (BitVec.ofNat 5 i).toNat = 31 at same
      rw [nat] at same
      omega
    have equal : BitVec.ofNat 5 i = dst ↔ i = dst.toNat := by
      rw [← BitVec.toNat_inj, nat]
    simp [readWord, general, general', equal, replace]
    all_goals split <;> rfl

theorem readWord_store (frame : Address) (cpu : Arm64.State) (value : Address) {word : Nat}
    (bound : word < 50) (loc : Location) (valid : validLocation loc) :
    readWord frame (cpu.setMem (cpu.mem.write64 (wordAddress frame word) value)) loc =
      replace (readWord frame cpu) (.stack word) (UInt64.ofBitVec value) loc := by
  cases loc with
  | register i => rfl
  | stack i =>
    simp only [readWord, mem_set_mem, readWord_write_word _ _ _ valid bound, replace, Location.stack.injEq]
    split <;> rfl

theorem register_location {r : Arm64.Reg} {loc : Location} (h : register r = some loc) :
    ∃ index : BitVec 5, r = .gpr index ∧ index ≠ 31#5 ∧ loc = .register index.toNat := by
  cases r with
  | sp | xzr => simp [register] at h
  | gpr index =>
    by_cases zero : index = 31#5
    · simp [register, zero] at h
    · exact ⟨index, rfl, zero, by simpa [register, zero] using h.symm⟩

theorem readWord_of_register {r : Arm64.Reg} {loc : Location} (h : register r = some loc)
    (cpu : Arm64.State) (frame : Address) :
    readWord frame cpu loc = UInt64.ofBitVec (cpu.readReg64 r) := by
  obtain ⟨index, rfl, _, rfl⟩ := register_location h
  simp [readWord]

structure RoundAccess (cpu : Arm64.State) : Prop where
  aligned : cpu.spAligned = true
  readable : ∀ n < 50, cpu.mem.canRead (wordAddress cpu.sp n) 8 = true
  writable : ∀ n < 50, cpu.mem.canWrite (wordAddress cpu.sp n) 8 = true

def loadsConstant : Arm64.Instr → Bool
  | .ldr .W64 .X64 false _ (.PostIndex ..) => true
  | _ => false

def ConstantAccess (cpu : Arm64.State) (rc : UInt64) (instruction : Arm64.Instr) : Prop :=
  loadsConstant instruction = true →
    cpu.mem.canRead (cpu.readReg64 .x6) 8 = true ∧
      cpu.mem.read64 (cpu.readReg64 .x6) = rc.toBitVec

theorem load_frame_word (cpu : Arm64.State) (access : RoundAccess cpu) (rc : UInt64)
    {dst : BitVec 5} (general : dst ≠ 31#5) {word : Nat} (inside : word < 50)
    {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu) loc =
    runWords rc [⟨.register dst.toNat, .read (.stack word)⟩] (readWord cpu.sp cpu) loc := by
  have read := access.readable word inside
  unfold wordAddress at read
  have result : Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu =
      (cpu.writeReg64 (.gpr dst) (cpu.mem.read64 (wordAddress cpu.sp word))).advancePC := by
    simp [Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, access.aligned, read, wordAddress]
  rw [result, readWord_advance, readWord_writeRegister cpu.sp cpu general _ _ valid]
  rfl

theorem store_frame_word (cpu : Arm64.State) (access : RoundAccess cpu) (rc : UInt64)
    {src : BitVec 5} {word : Nat} (inside : word < 50)
    {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.str .X64 (.gpr src) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu) loc =
    runWords rc [⟨.stack word, .read (.register src.toNat)⟩] (readWord cpu.sp cpu) loc := by
  have write := access.writable word inside
  unfold wordAddress at write
  have result : Arm64.execInstWithSvc Arm64.noSyscalls
      (.str .X64 (.gpr src) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu =
      (cpu.setMem (cpu.mem.write64 (wordAddress cpu.sp word) (cpu.readReg64 (.gpr src)))).advancePC := by
    simp [Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.Memory.writeSized, wordAddress, access.aligned, write]
  rw [result, readWord_advance, readWord_store cpu.sp cpu _ inside loc valid]
  simp [runWords, Term.eval, readWord]

theorem extract_rotate_word (cpu : Arm64.State) (rc : UInt64) {dst src : BitVec 5} (general : dst ≠ 31#5)
    {amount : Nat} (count : amount < 64) {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.extr .W64 (.gpr dst) (.gpr src) (.gpr src) amount) cpu) loc =
      runWords rc [⟨.register dst.toNat, .rotate (.read (.register src.toNat)) ((64 - amount) % 64)⟩]
        (readWord cpu.sp cpu) loc := by
  simp only [Arm64.execInstWithSvc, Arm64.State.writeReg, Nat.mod_eq_of_lt count, readWord_advance,
    readWord_writeRegister cpu.sp cpu general _ _ valid, extr_same_lane _ _ count,
    rotateRight_lane _ _ count, rotateLeft_lane _ _ (Nat.mod_lt _ (by decide : 0 < 64))]
  simp [runWords, Term.eval, readWord]

theorem load_frame_pair (cpu : Arm64.State) (access : RoundAccess cpu) (rc : UInt64)
    {a b : BitVec 5} (aReg : a ≠ 31#5) (bReg : b ≠ 31#5) {word : Nat} (inside : word + 1 < 50)
    {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu) loc =
    runWords rc [⟨.register a.toNat, .read (.stack word)⟩,
      ⟨.register b.toNat, .read (.stack (word + 1))⟩] (readWord cpu.sp cpu) loc := by
  let left := wordAddress cpu.sp word
  let right := wordAddress cpu.sp (word + 1)
  have advance : left + 8#64 = right := by
    simp [left, right, wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have readable : cpu.mem.canRead left 8 = true := access.readable _ (by omega)
  have following : cpu.mem.canRead right 8 = true := access.readable _ inside
  have result : Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu =
      ((cpu.writeReg64 (.gpr a) (cpu.mem.read64 left)).writeReg64 (.gpr b) (cpu.mem.read64 right)).advancePC := by
    simp only [Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, access.aligned, Arm64.evalAddrMode, read_sp]
    change (if !(cpu.mem.canRead left 8 && cpu.mem.canRead (left + 8#64) 8) then
        cpu.setStatus (.Exception "permission fault")
      else ((cpu.writeReg64 (.gpr a) (cpu.mem.read64 left)).writeReg64 (.gpr b)
        (cpu.mem.read64 (left + 8#64))).advancePC) = _
    simp [readable, following, advance]
  rw [result, readWord_advance, readWord_writeRegister _ _ bReg _ _ valid]
  unfold runWords
  simp only [List.foldl_cons, List.foldl_nil, Term.eval, replace]
  split
  · rfl
  · exact readWord_writeRegister _ _ aReg _ _ valid

theorem load_round_constant (cpu : Arm64.State) (rc : UInt64) {dst : BitVec 5}
    (general : dst ≠ 31#5) (readable : cpu.mem.canRead (cpu.readReg64 .x6) 8 = true)
    (constant : cpu.mem.read64 (cpu.readReg64 .x6) = rc.toBitVec)
    {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldr .W64 .X64 false (.gpr dst) (.PostIndex .x6 8#64)) cpu) loc =
    runWords rc [⟨.register 6, .add (.read (.register 6)) (.literal 8)⟩,
      ⟨.register dst.toNat, .roundConstant⟩] (readWord cpu.sp cpu) loc := by
  let next := cpu.writeReg64 .x6 (cpu.readReg64 .x6 + 8#64)
  have result : Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldr .W64 .X64 false (.gpr dst) (.PostIndex .x6 8#64)) cpu =
      (next.writeReg64 (.gpr dst) rc.toBitVec).advancePC := by
    simp [Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
      readable, constant, next]
  rw [result, readWord_advance, readWord_writeRegister _ _ general _ _ valid]
  unfold runWords
  simp only [List.foldl_cons, List.foldl_nil, Term.eval, replace]
  split
  · cases rc
    rfl
  · exact readWord_writeRegister _ _ (by decide : 6#5 ≠ 31#5) _ _ valid

theorem logic_word (cpu : Arm64.State) (rc : UInt64) (exclusive : Bool) {dst lhs rhs : BitVec 5}
    (general : dst ≠ 31#5) {loc : Location} (valid : validLocation loc) :
    let operation := if exclusive then Arm64.LogicalOp.EOR else .BIC
    let a := Term.read (.register lhs.toNat)
    let b := Term.read (.register rhs.toNat)
    let term := if exclusive then .xor a b else .and a (.not b)
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls
      (.logicalShift .W64 operation (.gpr dst) (.gpr lhs) (.gpr rhs) .LSL 0) cpu) loc =
    runWords rc [⟨.register dst.toNat, term⟩] (readWord cpu.sp cpu) loc := by
  let a := cpu.readReg64 (.gpr lhs)
  let b := cpu.readReg64 (.gpr rhs)
  let word := if exclusive then a ^^^ b else a &&& ~~~b
  let operation := if exclusive then Arm64.LogicalOp.EOR else .BIC
  have result : Arm64.execInstWithSvc Arm64.noSyscalls
      (.logicalShift .W64 operation (.gpr dst) (.gpr lhs) (.gpr rhs) .LSL 0) cpu =
      (cpu.writeReg64 (.gpr dst) word).advancePC := by
    cases exclusive <;> simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, operation, word, a, b]
  dsimp only
  rw [result, readWord_advance, readWord_writeRegister _ _ general _ _ valid]
  cases exclusive <;> simp [runWords, Term.eval, readWord, word, a, b]
  all_goals rfl

private theorem stack_location {offset : Address} {loc : Location} (h : stack offset = some loc) :
    ∃ word, loc = .stack word ∧ word < 50 ∧ BitVec.ofNat 64 (8 * word) = offset := by
  cases found : stackWord offset with
  | none => simp [stack, found] at h
  | some word =>
    have same : .stack word = loc := by simpa [stack, found] using h
    exact ⟨word, same.symm, stackWord_offset found⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
theorem roundInstruction_exec (cpu : Arm64.State) (access : RoundAccess cpu) (rc : UInt64)
    {instr : Arm64.Instr} {commands : List Assignment}
    (table : ConstantAccess cpu rc instr)
    (converted : roundInstruction instr = some commands)
    {loc : Location} (valid : validLocation loc) :
    readWord cpu.sp (Arm64.execInstWithSvc Arm64.noSyscalls instr cpu) loc =
      runWords rc commands (readWord cpu.sp cpu) loc := by
  cases instr with
  | ldr width size signed rt addr =>
    cases width <;> cases size <;> cases signed <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      try simp only [roundInstruction] at converted
      obtain ⟨reg, encoded, more⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨cell, selected, assignments⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨dst, rfl, general, rfl⟩ := register_location encoded
      obtain ⟨word, rfl, inside, atOffset⟩ := stack_location selected
      cases Option.some.inj assignments
      rw [← atOffset]
      exact load_frame_word cpu access rc general inside valid
    | PostIndex base offset =>
      by_cases post : base = .x6 ∧ offset = 8#64
      · rcases post with ⟨rfl, rfl⟩
        try simp only [roundInstruction] at converted
        obtain ⟨reg, encoded, assignments⟩ := Option.bind_eq_some_iff.mp converted
        obtain ⟨dst, rfl, general, rfl⟩ := register_location encoded
        cases Option.some.inj assignments
        exact load_round_constant cpu rc general (table rfl).1 (table rfl).2 valid
      · simp [roundInstruction, post] at converted
    | _ => simp [roundInstruction] at converted
  | str size rt addr =>
    cases size <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      try simp only [roundInstruction] at converted
      obtain ⟨cell, selected, more⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨reg, encoded, assignments⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨src, rfl, _, rfl⟩ := register_location encoded
      obtain ⟨word, rfl, inside, atOffset⟩ := stack_location selected
      cases Option.some.inj assignments
      rw [← atOffset]
      exact store_frame_word cpu access rc inside valid
    | _ => simp [roundInstruction] at converted
  | ldp width signed first second addr =>
    cases width <;> cases signed <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      try simp only [roundInstruction] at converted
      obtain ⟨r1, encoded1, h1⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨slot1, address1, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨r2, encoded2, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨slot2, address2, assignments⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨dst1, rfl, general1, rfl⟩ := register_location encoded1
      obtain ⟨dst2, rfl, general2, rfl⟩ := register_location encoded2
      obtain ⟨word1, rfl, bound1, at1⟩ := stack_location address1
      obtain ⟨word2, rfl, bound2, at2⟩ := stack_location address2
      have consecutive : word2 = word1 + 1 := by
        have equal := congrArg BitVec.toNat (at2.trans (congrArg (· + 8#64) at1.symm))
        change (BitVec.ofNat 64 (8 * word2)).toNat =
          (BitVec.ofNat 64 (8 * word1) + BitVec.ofNat 64 8).toNat at equal
        rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 8 * word2 < 2^64),
          Nat.mod_eq_of_lt (by omega : 8 * word1 + 8 < 2^64)] at equal
        omega
      subst word2
      cases Option.some.inj assignments
      rw [← at1]
      exact load_frame_pair cpu access rc general1 general2 bound2 valid
    | _ => simp [roundInstruction] at converted
  | extr width dst lhs rhs count =>
    cases width <;> try (simp [roundInstruction] at converted)
    by_cases rotation : lhs = rhs ∧ count < 64
    · obtain ⟨rfl, bound⟩ := rotation
      simp only [roundInstruction, guard, true_and, if_pos bound, pure, Option.bind_some] at converted
      obtain ⟨output, encodedDst, more⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨input, encodedSrc, assignments⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨d, rfl, general, rfl⟩ := register_location encodedDst
      obtain ⟨s, rfl, _, rfl⟩ := register_location encodedSrc
      cases Option.some.inj assignments
      exact extract_rotate_word cpu rc general bound valid
    · simp [roundInstruction, rotation, guard] at converted
  | logicalShift width op dst lhs rhs shift amount =>
    cases width <;> try (simp [roundInstruction] at converted)
    cases shift <;> try (simp [roundInstruction] at converted)
    cases amount <;> try (simp [roundInstruction] at converted)
    cases op <;> try (simp [roundInstruction] at converted)
    all_goals
      try simp only [roundInstruction] at converted
      obtain ⟨a, ea, rest⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨b, eb, tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨out, eo, assignments⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨left, rfl, _, rfl⟩ := register_location ea
      obtain ⟨right, rfl, _, rfl⟩ := register_location eb
      obtain ⟨register, rfl, general, rfl⟩ := register_location eo
      cases Option.some.inj assignments
      first | exact logic_word cpu rc true general valid | exact logic_word cpu rc false general valid
  | _ => simp [roundInstruction] at converted

end Crypto.Keccak256.ARM64
