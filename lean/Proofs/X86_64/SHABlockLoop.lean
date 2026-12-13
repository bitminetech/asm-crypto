import Proofs.X86_64.SHABlockFetch
import Proofs.X86_64.SHAOperandTrace
import Proofs.X86_64.OuterControl
import X86.Theorems

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256

theorem LoadedSteps.append {base : Val} {first last : List Instr} {s mid t : Cpu}
    (l : LoadedSteps base first s mid) (r : LoadedSteps base last mid t) :
    LoadedSteps base (first ++ last) s t := by
  induction l with
  | nil => exact r
  | cons f executed _ ih => exact .cons f executed (ih r)

theorem loadedOne (base : Val) (s : Cpu) (i : Instr) (off : Nat)
    (loaded : ImageLoaded base s) (live : s.stopped = false)
    (rip : s.rip = base + BitVec.ofNat 64 off) (offLt : off < functionBytes)
    (bound : off + i.len ≤ functionBytes) (decoded : decodeAt image off = some i) :
    LoadedSteps base [i] s (X86.step i s) := by
  have fetchEq := fetchedAt base s off i loaded rip offLt bound decoded
  have ran : stepLoaded base s = some (X86.step i s) := by
    simp [stepLoaded, live, fetchEq]
  exact .cons fetchEq ran (.nil _)

def blockTest : List Instr :=
  [⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩, ⟨.jcc .e 0x2a2, 6⟩]

private theorem test_bytes :
    decodeAt image 0xd1 = some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ ∧
      decodeAt image 0xd4 = some ⟨.jcc .e 0x2a2, 6⟩ := by decide +kernel

theorem noError (s : Cpu) (running : s.stopped = false) : s.ms = none := by
  cases e : s.ms <;> simp_all [Cpu.stopped]

def registerTest (r : GPR) (len : Nat) (d : Val) : List Instr :=
  [⟨.bin .test .q (.reg r) (.reg r), 3⟩, ⟨.jcc .e d, len⟩]

theorem register_test (base : Val) (s : Cpu) (off : Nat) (r : GPR) (len : Nat) (d : Val)
    (loaded : ImageLoaded base s) (live : s.stopped = false)
    (rip : s.rip = base + BitVec.ofNat 64 off)
    (within : off + 3 < functionBytes) (bound : off + 3 + len ≤ functionBytes)
    (firstDecode : decodeAt image off = some ⟨.bin .test .q (.reg r) (.reg r), 3⟩)
    (secondDecode : decodeAt image (off + 3) = some ⟨.jcc .e d, len⟩)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 (off + 3 + len) + d) = true) :
    ∃ out, LoadedSteps base (registerTest r len d) s out ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = s.regs ∧ out.xmm = s.xmm ∧
      out.rip = if s.regs.get r = 0 then base + BitVec.ofNat 64 (off + 3 + len) + d
        else base + BitVec.ofNat 64 (off + 3 + len) := by
  let test : Instr := ⟨.bin .test .q (.reg r) (.reg r), 3⟩
  let j : Instr := ⟨.jcc .e d, len⟩
  let mid := X86.step test s
  have a : off < functionBytes := by omega
  have b : off + test.len ≤ functionBytes := by change off + 3 ≤ functionBytes; omega
  have first := loadedOne base s test off loaded live rip a b firstDecode
  have testRan : mid = { s.undefBit.2 with rip := s.rip + 3, flags := Flags.logic .q (s.regs.get r) s.undefBit.1 s.flags } := by
    simp [mid, test, X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.setFlags, Cpu.setRip, Flags.logic, Cpu.undefBit]
  have middlePC : mid.rip = base + BitVec.ofNat 64 (off + 3) := by
    rw [testRan]
    change s.rip + BitVec.ofNat 64 3 = _
    rw [rip, BitVec.ofNat_add, BitVec.add_assoc]
  have middleLive : mid.stopped = false := by rw [testRan]; exact live
  have middleMem : mid.mem = s.mem := by rw [testRan]; rfl
  have middleLoaded : ImageLoaded base mid := by
    intro k inside
    rw [middleMem]
    exact loaded k inside
  have second := loadedOne base mid j (off + 3) middleLoaded middleLive middlePC within bound secondDecode
  have after : mid.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + 3 + len) := by
    rw [middlePC, BitVec.ofNat_add (off + 3) len, BitVec.add_assoc]
  have target : canonical (mid.rip + BitVec.ofNat 64 len + d) = true := by rw [after]; exact canonicalTarget
  refine ⟨_, first.append second, ?_⟩
  rw [Crypto.X86_64.branch_run mid .e len d (noError mid middleLive) target, after, testRan]
  refine ⟨live, rfl, rfl, rfl, ?_⟩
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]

theorem blocks_test (base : Val) (s : Cpu) (loaded : ImageLoaded base s)
    (live : s.stopped = false) (rip : s.rip = base + 0xd1)
    (canonicalTarget : canonical (base + 0x37c) = true) :
    ∃ out, LoadedSteps base blockTest s out ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = s.regs ∧ out.xmm = s.xmm ∧
      out.rip = if s.regs.get .r8 = 0 then base + 0x37c else base + 0xda := by
  have edge : base + BitVec.ofNat 64 (0xd1 + 3 + 6) + (0x2a2 : Val) = base + 0x37c := by
    rw [BitVec.add_assoc]
    exact congrArg (fun off : Val => base + off) (by decide +kernel)
  have valid : canonical (base + BitVec.ofNat 64 (0xd1 + 3 + 6) + (0x2a2 : Val)) = true := by
    rw [edge]; exact canonicalTarget
  obtain ⟨out, steps, ok, mem, regs, xmm, endPC⟩ :=
    register_test base s 0xd1 .r8 6 0x2a2 loaded live rip (by decide) (by decide) test_bytes.1 test_bytes.2 valid
  rw [edge] at endPC
  exact ⟨out, steps, ok, mem, regs, xmm, endPC⟩

private def bumpInput : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 64), 4⟩
private def decCounter : Instr := ⟨.un .dec .q (.reg .r8), 3⟩
private def loopJump : Instr := ⟨.jmp (.rel (-0x2ab)), 5⟩
def advanceLoop : List Instr := [bumpInput, decCounter, loopJump]

private theorem advance_bytes :
    decodeAt image 0x370 = some bumpInput ∧ decodeAt image 0x374 = some decCounter ∧
      decodeAt image 0x377 = some loopJump := by decide +kernel

private theorem ImageLoaded.congr {base : Val} {s t : Cpu} (initial : ImageLoaded base s)
    (mem : t.mem = s.mem) : ImageLoaded base t := by
  intro off hi
  rw [mem]
  exact initial off hi

private theorem bump_step (s : Cpu) (live : s.stopped = false) :
    X86.step bumpInput s = {s with rip := s.rip + 4, regs := s.regs.set .rdx (s.regs.get .rdx + 64), flags := Flags.add .q (s.regs.get .rdx) 64 s.flags} := by
  simp [bumpInput, X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Flags.addResult]

private theorem dec_step (s : Cpu) (live : s.stopped = false) :
    X86.step decCounter s = {s with rip := s.rip + 3, regs := s.regs.set .r8 (s.regs.get .r8 - 1), flags := Flags.dec .q (s.regs.get .r8) s.flags} := by
  simp [decCounter, X86.step, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Flags.subResult]

private theorem jump_step (s : Cpu) (live : s.stopped = false) (pc : Val)
    (edge : s.rip + 5#64 + (-0x2ab : Val) = pc) (valid : canonical pc = true) :
    X86.step loopJump s = {s with rip := pc} := by
  have edge' : s.rip + BitVec.ofNat 64 5 + (-0x2ab : Val) = pc := edge
  have canonicalEdge : canonical (s.rip + BitVec.ofNat 64 5 + (-0x2ab : Val)) := by rw [edge']; exact valid
  have executed := X86.step_jmp_rel (s := s) (len := 5) (-0x2ab : Val) (noError s live) canonicalEdge
  exact executed.trans (congrArg (fun address => {s with rip := address}) edge')

theorem advance_loop (base : Val) (s : Cpu) (loaded : ImageLoaded base s)
    (live : s.stopped = false) (rip : s.rip = base + 0x370)
    (canonicalTarget : canonical (base + 0xd1) = true) :
    ∃ out, LoadedSteps base advanceLoop s out ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = (s.regs.set .rdx (s.regs.get .rdx + 64)).set .r8 (s.regs.get .r8 - 1) ∧
      out.xmm = s.xmm ∧ out.rip = base + 0xd1 := by
  let a := X86.step bumpInput s
  let b := X86.step decCounter a
  have aStep : a = _ := bump_step s live
  have aLive : a.stopped = false := by rw [aStep]; exact live
  have aMem : a.mem = s.mem := by rw [aStep]
  have aPC : a.rip = base + 0x374 := by simp [aStep, rip, BitVec.add_assoc]
  have bStep : b = _ := dec_step a aLive
  have bLive : b.stopped = false := by rw [bStep]; exact aLive
  have bMem : b.mem = a.mem := by rw [bStep]
  have bPC : b.rip = base + 0x377 := by simp [bStep, aPC, BitVec.add_assoc]
  have edge : b.rip + 5#64 + (-0x2ab : Val) = base + 0xd1 := by
    rw [bPC, BitVec.add_assoc, BitVec.add_assoc]
    change base + (0x377#64 + (5#64 + (-0x2ab : Val))) = base + 0xd1#64
    exact congrArg (fun off : Val => base + off) (by decide +kernel)
  have cStep := jump_step b bLive _ edge canonicalTarget
  have ra := loadedOne base s bumpInput 0x370 loaded live rip (by decide) (by decide) advance_bytes.1
  have rb := loadedOne base a decCounter 0x374 (loaded.congr aMem) aLive aPC
    (by decide) (by decide) advance_bytes.2.1
  have rc := loadedOne base b loopJump 0x377 (loaded.congr (bMem.trans aMem)) bLive bPC
    (by decide) (by decide) advance_bytes.2.2
  refine ⟨_, ra.append (rb.append rc), ?_⟩
  rw [cStep, bStep, aStep]
  exact ⟨live, rfl, by simp [Regs.get_set_ne], rfl, rfl⟩

def blockAt (mem : Mem) (source : Val) : Vector (BitVec 32) 16 :=
  Spec.inputWords ⟨(Array.range 64).map fun i => UInt8.ofNat (mem.read (source + BitVec.ofNat 64 i)).toNat⟩ 0

private theorem inputBlock_at (s : Cpu) : inputBlock s = blockAt s.mem (s.regs.get .rdx) := rfl

def blockLoopCode : Nat → List Instr
  | 0 => blockTest
  | n + 1 => blockTest ++ compressionInstructions ++ advanceLoop ++ blockLoopCode n

private def foldBlocks (compress : Vector (BitVec 32) 16 → Spec.State → Spec.State)
    (mem : Mem) : Nat → Val → Spec.State → Spec.State
  | 0, _, initial => initial
  | n + 1, source, initial =>
      foldBlocks compress mem n (source + 64) (compress (blockAt mem source) initial)

def compressBlocks (mem : Mem) (source : Val) (n : Nat) (initial : Spec.State) : Spec.State :=
  foldBlocks Spec.compression mem n source initial

private theorem compressBlocks_succ (mem : Mem) (source : Val) (n : Nat) (initial : Spec.State) :
    compressBlocks mem source (n + 1) initial =
      compressBlocks mem (source + 64) n (Spec.compression (blockAt mem source) initial) :=
  foldBlocks.eq_2 Spec.compression mem source initial n

private theorem foldBlocks_fin (compress : Vector (BitVec 32) 16 → Spec.State → Spec.State)
    (mem : Mem) (n : Nat) (source : Val) (initial : Spec.State) :
    foldBlocks compress mem n source initial =
      Fin.foldl n (fun state (i : Fin n) =>
        compress (blockAt mem (source + BitVec.ofNat 64 (64 * i.val))) state) initial := by
  induction n generalizing source initial with
  | zero => rw [foldBlocks.eq_1, Fin.foldl_zero]
  | succ n ih =>
    rw [foldBlocks.eq_2, Fin.foldl_succ, ih]
    simp only [Fin.val_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0 by decide +kernel]
    rw [show source + (0 : Val) = source from BitVec.add_zero source]
    apply Crypto.Reference.WordModel.fin_foldl_ext
    intro state i
    have sameAddr :
        source + 64 + BitVec.ofNat 64 (64 * i.val) = source + BitVec.ofNat 64 (64 * i.succ.val) := by
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
      rw [BitVec.add_assoc]
      apply congrArg (fun offset => source + offset)
      exact BitVec.add_comm _ _
    exact congrArg (fun addr => compress (blockAt mem addr) state) sameAddr

theorem compressBlocks_eq_fold (mem : Mem) (n : Nat) (source : Val) (initial : Spec.State) :
    compressBlocks mem source n initial =
      Fin.foldl n (fun state (i : Fin n) =>
        Spec.compression (blockAt mem (source + BitVec.ofNat 64 (64 * i.val))) state) initial :=
  foldBlocks_fin Spec.compression mem n source initial

structure BlockLoopResult (base : Val) (n : Nat) (s out : Cpu) (initial : Spec.State) : Prop where
  steps : LoadedSteps base (blockLoopCode n) s out
  live : out.stopped = false
  rip : out.rip = base + 0x37c
  mem : out.mem = s.mem
  counter : out.regs.get .r8 = 0
  preserved : ∀ r, r ≠ .rdx → r ≠ .r8 → out.regs.get r = s.regs.get r
  mask : out.getXmm .x8 = s.getXmm .x8
  first : out.getXmm .x1 = abef (compressBlocks s.mem (s.regs.get .rdx) n initial)
  second : out.getXmm .x2 = cdgh (compressBlocks s.mem (s.regs.get .rdx) n initial)

set_option maxRecDepth 8192 in
/-- The actual block-test, compression, pointer update, decrement and jump
execute for every input counter up to its 64-bit representation limit. -/
theorem block_loop (base : Val) (s : Cpu) (n : Nat) (initial : Spec.State)
    (size : n < 2 ^ 64) (loaded : ImageLoaded base s)
    (running : s.stopped = false) (rip : s.rip = base + 0xd1)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (aligned : base.toNat % 16 = 0)
    (count : s.regs.get .r8 = BitVec.ofNat 64 n)
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial) :
    ∃ out, BlockLoopResult base n s out initial := by
  induction n generalizing s initial with
  | zero =>
    obtain ⟨out, exe, live, mem, regs, xmm, pc⟩ := blocks_test base s loaded running rip branchExit
    refine ⟨out, ⟨exe, live, by simpa [count] using pc, mem, by rw [regs, count]; rfl,
      fun r _ _ => congrArg (fun rs => rs.get r) regs,
      ?_, ?_, ?_⟩⟩
    · change out.xmm.get .x8 = s.xmm.get .x8
      rw [xmm]
    · change out.xmm.get .x1 = abef initial
      rw [xmm]
      exact first
    · change out.xmm.get .x2 = cdgh initial
      rw [xmm]
      exact second
  | succ n ih =>
    obtain ⟨top, test, topLive, topMem, topRegs, topXmm, topPC⟩ := blocks_test base s loaded running rip branchExit
    have topPC : top.rip = base + 0xda := by
      rw [topPC, if_neg]
      rw [count]
      intro h
      have : (BitVec.ofNat 64 (n + 1)).toNat = 0 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size] at this
      omega
    have sameXmm (r : XmmReg) : top.getXmm r = s.getXmm r := by
      change top.xmm.get r = s.xmm.get r
      rw [topXmm]
    have topPool : top.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128) := by rw [topRegs, pool]
    obtain ⟨mid, compressed, midPC, midLive, midRegs, midMem, midMask, mid1, mid2⟩ :=
      compression_loaded base top initial (loaded.congr topMem) topLive topPC aligned topPool
        ((sameXmm .x8).trans mask) ((sameXmm .x1).trans first) ((sameXmm .x2).trans second)
    obtain ⟨next, advance, nextLive, nextMem, nextRegs, nextXmm, nextPC⟩ :=
      advance_loop base mid (loaded.congr (midMem.trans topMem)) midLive midPC branchLoop
    have source : next.regs.get .rdx = s.regs.get .rdx + 64 := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rdx), Regs.get_set_same, midRegs, topRegs]
    have nextCount : next.regs.get .r8 = BitVec.ofNat 64 n := by
      rw [nextRegs, Regs.get_set_same, midRegs, topRegs, count, BitVec.ofNat_add]
      change BitVec.ofNat 64 n + BitVec.ofNat 64 1 - BitVec.ofNat 64 1 = _
      rw [BitVec.add_sub_cancel]
    have nextKeep (r : GPR) (noD : r ≠ .rdx) (no8 : r ≠ .r8) :
        next.regs.get r = s.regs.get r := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ no8.symm, Regs.get_set_ne _ _ _ _ noD.symm, midRegs, topRegs]
    have nextX (r : XmmReg) : next.getXmm r = mid.getXmm r := by
      change next.xmm.get r = mid.xmm.get r
      rw [nextXmm]
    have mem : next.mem = s.mem := nextMem.trans (midMem.trans topMem)
    have maskEq : next.getXmm .x8 = s.getXmm .x8 := (nextX _).trans (midMask.trans (sameXmm _))
    let state := Spec.compression (blockAt s.mem (s.regs.get .rdx)) initial
    have common : Spec.compression (inputBlock top) initial = state := by
      rw [inputBlock_at, topMem, topRegs]
    have firstEq : next.getXmm .x1 = abef state := (nextX _).trans (mid1.trans (congrArg abef common))
    have secondEq : next.getXmm .x2 = cdgh state := (nextX _).trans (mid2.trans (congrArg cdgh common))
    obtain ⟨out, result⟩ := ih next state (by omega) (loaded.congr mem) nextLive nextPC nextCount
      ((nextKeep _ (by decide) (by decide)).trans pool) (maskEq.trans mask) firstEq secondEq
    refine ⟨out, ⟨?_, result.live, result.rip, result.mem.trans mem, result.counter,
      fun r noD no8 => (result.preserved r noD no8).trans (nextKeep r noD no8),
      result.mask.trans maskEq, ?_, ?_⟩⟩
    · rw [blockLoopCode]
      exact ((test.append compressed).append advance).append result.steps
    · rw [result.first, mem, source, compressBlocks_succ]
    · rw [result.second, mem, source, compressBlocks_succ]

def paddingTest := registerTest .r11 2 0xe

private theorem padding_test_bytes :
    decodeAt image 0x37c = some ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩ ∧
      decodeAt image 0x37f = some ⟨.jcc .e 0xe, 2⟩ := by decide +kernel

theorem padding_test (base : Val) (s : Cpu) (loaded : ImageLoaded base s)
    (live : s.stopped = false) (rip : s.rip = base + 0x37c)
    (valid : canonical (base + 0x38f) = true) :
    ∃ out, LoadedSteps base paddingTest s out ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = s.regs ∧ out.xmm = s.xmm ∧
      out.rip = if s.regs.get .r11 = 0 then base + 0x38f else base + 0x381 := by
  have edge : base + BitVec.ofNat 64 (0x37c + 3 + 2) + (0xe : Val) = base + 0x38f := by
    rw [BitVec.add_assoc]
    exact congrArg (fun off : Val => base + off) (by decide +kernel)
  have canonicalEdge : canonical (base + BitVec.ofNat 64 (0x37c + 3 + 2) + (0xe : Val)) = true := by
    rw [edge]; exact valid
  obtain ⟨out, steps, ok, mem, regs, xmm, endPC⟩ :=
    register_test base s 0x37c .r11 2 0xe loaded live rip (by decide) (by decide)
      padding_test_bytes.1 padding_test_bytes.2 canonicalEdge
  rw [edge] at endPC
  exact ⟨out, steps, ok, mem, regs, xmm, endPC⟩

private def paddingSource : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
private def paddingCount : Instr := ⟨.mov .q (.reg .r8) (.reg .r11), 3⟩
private def clearPhase : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def paddingJump : Instr := ⟨.jmp (.rel (-0x2be)), 5⟩
def paddingSwitch := [paddingSource, paddingCount, clearPhase, paddingJump]

private theorem padding_switch_bytes :
    decodeAt image 0x381 = some paddingSource ∧ decodeAt image 0x384 = some paddingCount ∧
    decodeAt image 0x387 = some clearPhase ∧ decodeAt image 0x38a = some paddingJump := by decide +kernel

private theorem mov3 (s : Cpu) (dst src : GPR) (ok : s.stopped = false) :
    X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s =
      {s with rip := s.rip + 3, regs := s.regs.set dst (s.regs.get src)} := by
  simpa [Cpu.getReg, Value.writeView] using X86.step_mov_reg_reg (s := s) (len := 3) .q dst src (noError s ok)

private theorem clear_phase (s : Cpu) (ok : s.stopped = false) :
    X86.step clearPhase s =
      {s.undefBit.2 with rip := s.rip + 3, regs := s.regs.set .r11 0, flags := Flags.logic .d 0 s.undefBit.1 s.flags} := by
  simp [clearPhase, X86.step, ok, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Cpu.undefBit]

  exact ⟨rfl, rfl⟩

theorem padding_switch (base : Val) (s : Cpu) (loaded : ImageLoaded base s)
    (live : s.stopped = false) (rip : s.rip = base + 0x381)
    (valid : canonical (base + 0xd1) = true) :
    ∃ out, LoadedSteps base paddingSwitch s out ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = ((s.regs.set .rdx (s.regs.get .rsp)).set .r8 (s.regs.get .r11)).set .r11 0 ∧
      out.xmm = s.xmm ∧ out.rip = base + 0xd1 := by
  let a := X86.step paddingSource s
  let b := X86.step paddingCount a
  let c := X86.step clearPhase b
  have aStep : a = _ := mov3 s .rdx .rsp live
  have aLive : a.stopped = false := by rw [aStep]; exact live
  have aMem : a.mem = s.mem := by rw [aStep]
  have aPC : a.rip = base + 0x384 := by simp [aStep, rip, BitVec.add_assoc]
  have bStep : b = _ := mov3 a .r8 .r11 aLive
  have bLive : b.stopped = false := by rw [bStep]; exact aLive
  have bMem : b.mem = a.mem := by rw [bStep]
  have bPC : b.rip = base + 0x387 := by simp [bStep, aPC, BitVec.add_assoc]
  have cStep : c = _ := clear_phase b bLive
  have cLive : c.stopped = false := by rw [cStep]; exact bLive
  have cMem : c.mem = b.mem := by rw [cStep]; rfl
  have cPC : c.rip = base + 0x38a := by simp [cStep, bPC, BitVec.add_assoc]
  have edge : c.rip + BitVec.ofNat 64 5 + (-0x2be : Val) = base + 0xd1 := by
    rw [cPC, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (fun off : Val => base + off) (by decide +kernel)
  have canonicalEdge : canonical (c.rip + BitVec.ofNat 64 5 + (-0x2be : Val)) := by rw [edge]; exact valid
  have dStep : X86.step paddingJump c = {c with rip := base + 0xd1} :=
    (X86.step_jmp_rel (s := c) (len := 5) (-0x2be : Val) (noError c cLive) canonicalEdge).trans
      (congrArg (fun addr => {c with rip := addr}) edge)
  have ra := loadedOne base s paddingSource 0x381 loaded live rip (by decide) (by decide) padding_switch_bytes.1
  have rb := loadedOne base a paddingCount 0x384 (loaded.congr aMem) aLive aPC
    (by decide) (by decide) padding_switch_bytes.2.1
  have rc := loadedOne base b clearPhase 0x387 (loaded.congr (bMem.trans aMem)) bLive bPC
    (by decide) (by decide) padding_switch_bytes.2.2.1
  have rd := loadedOne base c paddingJump 0x38a (loaded.congr (cMem.trans (bMem.trans aMem))) cLive cPC
    (by decide) (by decide) padding_switch_bytes.2.2.2
  refine ⟨_, ra.append (rb.append (rc.append rd)), ?_⟩
  rw [dStep, cStep, bStep, aStep]
  exact ⟨live, rfl, by simp [Regs.get_set_ne], rfl, rfl⟩

def preparedLoopsCode (dataBlocks padBlocks : Nat) : List Instr :=
  blockLoopCode dataBlocks ++ paddingTest ++ paddingSwitch ++ blockLoopCode padBlocks ++ paddingTest

/-- The decoded phase switch runs the padding blocks from the prepared stack
once and then falls through to the digest serializer. -/
theorem prepared_loops (base : Val) (s : Cpu) (dataBlocks padBlocks : Nat) (initial : Spec.State)
    (dataBound : dataBlocks < 2 ^ 64) (padBound : padBlocks < 2 ^ 64) (nonempty : 0 < padBlocks)
    (loaded : ImageLoaded base s) (running : s.stopped = false) (rip : s.rip = base + 0xd1)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (branchDigest : canonical (base + 0x38f) = true) (aligned : base.toNat % 16 = 0)
    (count : s.regs.get .r8 = BitVec.ofNat 64 dataBlocks)
    (phase : s.regs.get .r11 = BitVec.ofNat 64 padBlocks)
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial) :
    let ref := compressBlocks s.mem (s.regs.get .rsp) padBlocks
      (compressBlocks s.mem (s.regs.get .rdx) dataBlocks initial)
    ∃ out, LoadedSteps base (preparedLoopsCode dataBlocks padBlocks) s out ∧
      out.rip = base + 0x38f ∧ out.stopped = false ∧ out.mem = s.mem ∧
      (∀ r, r ≠ .r8 → r ≠ .r11 → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
      out.getXmm .x8 = shuffleMask ∧ out.getXmm .x1 = abef ref ∧ out.getXmm .x2 = cdgh ref := by
  obtain ⟨dataOut, data⟩ := block_loop base s dataBlocks initial dataBound loaded running rip
    branchExit branchLoop aligned count pool mask first second
  obtain ⟨padTest, test, tested, testedMem, testedRegs, testedXmm, testedPC⟩ :=
    padding_test base dataOut (loaded.congr data.mem) data.live data.rip branchDigest
  have phaseNonzero : dataOut.regs.get .r11 ≠ 0 := by
    rw [data.preserved _ (by decide) (by decide), phase]
    intro h
    have zero : (BitVec.ofNat 64 padBlocks).toNat = 0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt padBound] at zero
    omega
  have padEntry : padTest.rip = base + 0x381 := by rw [testedPC, if_neg phaseNonzero]
  obtain ⟨padStart, switch, switched, switchedMem, switchedRegs, switchedXmm, switchedPC⟩ :=
    padding_switch base padTest (loaded.congr (testedMem.trans data.mem)) tested padEntry branchLoop
  have sameMem : padStart.mem = s.mem := switchedMem.trans (testedMem.trans data.mem)
  have sameXmm (r : XmmReg) : padStart.getXmm r = dataOut.getXmm r := by
    change padStart.xmm.get r = dataOut.xmm.get r
    rw [switchedXmm, testedXmm]
  have saved (r : GPR) (no8 : r ≠ .r8) (no11 : r ≠ .r11) (noD : r ≠ .rdx) :
      padStart.regs.get r = s.regs.get r := by
    rw [switchedRegs, Regs.get_set_ne _ _ _ _ no11.symm, Regs.get_set_ne _ _ _ _ no8.symm,
      Regs.get_set_ne _ _ _ _ noD.symm, testedRegs, data.preserved r noD no8]
  have padSource : padStart.regs.get .rdx = s.regs.get .rsp := by
    rw [switchedRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rdx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rdx), Regs.get_set_same, testedRegs,
      data.preserved .rsp (by decide) (by decide)]
  have padCount : padStart.regs.get .r8 = BitVec.ofNat 64 padBlocks := by
    rw [switchedRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .r8), Regs.get_set_same,
      testedRegs, data.preserved .r11 (by decide) (by decide), phase]
  have padZero : padStart.regs.get .r11 = 0 := by rw [switchedRegs, Regs.get_set_same]
  let h := compressBlocks s.mem (s.regs.get .rdx) dataBlocks initial
  obtain ⟨padOut, padded⟩ := block_loop base padStart padBlocks h padBound (loaded.congr sameMem)
    switched switchedPC branchExit branchLoop aligned padCount ((saved _ (by decide) (by decide) (by decide)).trans pool)
    ((sameXmm _).trans (data.mask.trans mask)) ((sameXmm _).trans data.first) ((sameXmm _).trans data.second)
  obtain ⟨out, ret, ready, retMem, retRegs, retXmm, retPC⟩ :=
    padding_test base padOut (loaded.congr (padded.mem.trans sameMem)) padded.live padded.rip branchDigest
  have endPC : out.rip = base + 0x38f := by
    rw [retPC, padded.preserved .r11 (by decide) (by decide), padZero, if_pos rfl]
  have finalXmm (r : XmmReg) : out.getXmm r = padOut.getXmm r :=
    congrArg (fun x : Xmms => x.get r) retXmm
  refine ⟨out, ((((data.steps.append test).append switch).append padded.steps).append ret),
    endPC, ready, retMem.trans (padded.mem.trans sameMem), ?_, ?_, ?_, ?_⟩
  · intro r no8 no11 noD
    rw [retRegs, padded.preserved r noD no8, saved r no8 no11 noD]
  · exact (finalXmm _).trans (padded.mask.trans ((sameXmm _).trans (data.mask.trans mask)))
  · rw [finalXmm, padded.first, sameMem, padSource]
  · rw [finalXmm, padded.second, sameMem, padSource]

theorem padding_switch_trace_eq {base s t out other x y}
    (l : ObservedSteps base paddingSwitch s out x) (r : ObservedSteps base paddingSwitch t other y)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (endPC : out.rip = other.rip) (endSP : out.regs.get .rsp = other.regs.get .rsp) :
    x = y := by
  change ObservedSteps base ([paddingSource,paddingCount,clearPhase] ++ [paddingJump]) s out x at l
  change ObservedSteps base ([paddingSource,paddingCount,clearPhase] ++ [paddingJump]) t other y at r
  obtain ⟨mid,left,right,rfl,front,back⟩ := l.splitAt
  obtain ⟨next,left',right',rfl,front',back'⟩ := r.splitAt
  obtain ⟨same,startPC,startSP⟩ := front.straight_trace_eq front' (fun i hi v live => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [show X86.step paddingSource v = _ from mov3 v .rdx .rsp live]
      exact ⟨rfl,Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp),rfl⟩
    · rw [show X86.step paddingCount v = _ from mov3 v .r8 .r11 live]
      exact ⟨rfl,Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rsp),rfl⟩
    · rw [clear_phase v live]
      exact ⟨rfl,Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rsp),rfl⟩) pc sp
  rw [same,back.single_trace_eq back' startPC startSP endPC endSP rfl]

end Crypto.X86_64.SHA
