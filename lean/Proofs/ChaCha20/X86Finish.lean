import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.X86Initialize
import Proofs.X86_64.Return

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

def finishStart : Nat := 0x12b

def reloadPrefix : List Instr :=
  [⟨.vload .dqu .x4 (relative 0x34d#64), 8⟩, ⟨.vbin .addd .x0 .x4, 4⟩,
   ⟨.vload .dqu .x4 (fromReg .rdi), 4⟩, ⟨.vbin .addd .x1 .x4, 4⟩,
   ⟨.vload .dqu .x4 (fromReg .rdi 16#64), 5⟩, ⟨.vbin .addd .x2 .x4, 4⟩]

def feedCode : List Instr :=
  reloadPrefix ++ nonceCode .x4 ++ [⟨.vbin .addd .x3 .x4, 4⟩]

def stores : List Instr :=
  [⟨.vstore .dqu (fromReg .rcx) .x0, 4⟩, ⟨.vstore .dqu (fromReg .rcx 16#64) .x1, 5⟩,
   ⟨.vstore .dqu (fromReg .rcx 32#64) .x2, 5⟩, ⟨.vstore .dqu (fromReg .rcx 48#64) .x3, 5⟩]

def returnInstr : Instr := ⟨.ret, 1⟩

set_option maxHeartbeats 6500000 in
theorem finish_decoded :
    (blockCode.map fun sites => (sites.filter fun (off, _) => finishStart ≤ off).map Prod.snd) =
      some (feedCode ++ stores ++ [returnInstr]) := by decide +kernel

def feedRows (s : Cpu) : Xmms :=
  let x := s.xmm
  let k1 := s.readMem128 (keyAddress s)
  let k2 := s.readMem128 (keyAddress s + 16#64)
  let a := x.set .x0 (vbinApply .addd (x.get .x0) constantVector)
  let b := a.set .x1 (vbinApply .addd (x.get .x1) k1)
  (b.set .x2 (vbinApply .addd (x.get .x2) k2)).set .x3 (vbinApply .addd (x.get .x3) (nonceVector s))

private theorem loadDqu (s : Cpu) (live : s.stopped = false) (r : XmmReg) (addr : Ea) (size : Nat) (unlocked : addr.lock = false) :
    step ⟨.vload .dqu r addr, size⟩ s =
      (s.setXmm r (s.readMem128 (addr.addr s (s.rip + BitVec.ofNat 64 size)))).setRip
        (s.rip + BitVec.ofNat 64 size) := by
  simp [step, live, Op.lockIllegal, VMovKind.aligned, unlocked]

private theorem addRows (s : Cpu) (live : s.stopped = false) (a b : XmmReg) :
    step ⟨.vbin .addd a b, 4⟩ s =
      (s.setXmm a (vbinApply .addd (s.getXmm a) (s.getXmm b))).setRip (s.rip + 4#64) := by
  simp (config := { decide := true }) [step, live, Op.lockIllegal, vbinFlags, VBinKind.isMinMax]

private def feedPair (r : XmmReg) (addr : Ea) (size : Nat) : List Instr :=
  [⟨.vload .dqu .x4 addr, size⟩, ⟨.vbin .addd r .x4, 4⟩]

private theorem pair_effect (s : Cpu) (live : s.stopped = false) (r : XmmReg) (other : r ≠ .x4)
    (addr : Ea) (size : Nat) (unlocked : addr.lock = false) :
    let w := s.readMem128 (addr.addr s (s.rip + BitVec.ofNat 64 size))
    execute (feedPair r addr size) s =
      {s with rip := s.rip + (BitVec.ofNat 64 size + 4#64)
              xmm := (s.xmm.set .x4 w).set r (vbinApply .addd (s.getXmm r) w)} := by
  have liveSet (v : BitVec 128) (p : Val) : ((s.setXmm .x4 v).setRip p).stopped = false := live
  simp only [feedPair, execute, List.foldl_cons, List.foldl_nil,
    loadDqu s live _ addr size unlocked, addRows _ (liveSet _ _) r .x4]
  simp [Cpu.setRip, Cpu.setXmm, Cpu.getXmm, Xmms.get_set_ne _ .x4 r _ other.symm, BitVec.add_assoc]

private theorem append_runs (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private def setFedRow (s : Cpu) (r : XmmReg) (v : BitVec 128) (n : Val) : Cpu :=
  {s with rip := s.rip + n
          xmm := (s.xmm.set .x4 v).set r (vbinApply .addd (s.getXmm r) v)}

private theorem feed_constants (s : Cpu) (live : s.stopped = false)
    (contents : s.readMem128 (s.rip + 0x355#64) = constantVector) :
    execute (feedPair .x0 (relative 0x34d#64) 8) s = setFedRow s .x0 constantVector 12#64 := by
  have addr : (relative 0x34d#64).addr s (s.rip + 8#64) = s.rip + 0x355#64 := by
    simp [relative, Ea.addr, Ea.offset, BitVec.add_assoc]
  rw [pair_effect s live _ (by decide) _ _ rfl]
  change setFedRow s .x0 (s.readMem128 ((relative 0x34d#64).addr s (s.rip + 8#64))) (8#64 + 4#64) = _
  rw [addr, contents]
  simp only [BitVec.reduceAdd]

private theorem feed_key_low (s : Cpu) (live : s.stopped = false) :
    execute (feedPair .x1 (fromReg .rdi) 4) s = setFedRow s .x1 (s.readMem128 (keyAddress s)) 8#64 := by
  have addr : (fromReg .rdi).addr s (s.rip + 4#64) = keyAddress s := by
    simp [fromReg, Ea.addr, Ea.offset, keyAddress, Cpu.getReg]
  rw [pair_effect s live _ (by decide) _ _ rfl]
  change setFedRow s .x1 (s.readMem128 ((fromReg .rdi).addr s (s.rip + 4#64))) (4#64 + 4#64) = _
  rw [addr]
  simp only [BitVec.reduceAdd]

private theorem feed_key_high (s : Cpu) (live : s.stopped = false) :
    execute (feedPair .x2 (fromReg .rdi 16#64) 5) s =
      setFedRow s .x2 (s.readMem128 (keyAddress s + 16#64)) 9#64 := by
  have addr : (fromReg .rdi 16#64).addr s (s.rip + 5#64) = keyAddress s + 16#64 := by
    simp [fromReg, Ea.addr, Ea.offset, keyAddress, Cpu.getReg]
  rw [pair_effect s live _ (by decide) _ _ rfl]
  change setFedRow s .x2 (s.readMem128 ((fromReg .rdi 16#64).addr s (s.rip + 5#64))) (5#64 + 4#64) = _
  rw [addr]
  simp only [BitVec.reduceAdd]

private theorem feed_registers (x : Xmms) (w0 w1 w2 w3 : BitVec 128) :
    let a := (x.set .x4 w0).set .x0 (vbinApply .addd (x.get .x0) w0)
    let b := (a.set .x4 w1).set .x1 (vbinApply .addd (a.get .x1) w1)
    let c := (b.set .x4 w2).set .x2 (vbinApply .addd (b.get .x2) w2)
    let d := (((x.set .x0 (vbinApply .addd (x.get .x0) w0)).set .x1
      (vbinApply .addd (x.get .x1) w1)).set .x2 (vbinApply .addd (x.get .x2) w2)).set .x3
        (vbinApply .addd (x.get .x3) w3)
    c = (d.set .x3 (x.get .x3)).set .x4 w2 := by
  cases x
  rfl

private theorem feed_bank (s : Cpu) :
    let a := setFedRow s .x0 constantVector 12#64
    let b := setFedRow a .x1 (a.readMem128 (keyAddress a)) 8#64
    setFedRow b .x2 (b.readMem128 (keyAddress b + 16#64)) 9#64 =
      {s with
        rip := s.rip + 29#64
        xmm := ((feedRows s).set .x3 (s.getXmm .x3)).set .x4 (s.readMem128 (keyAddress s + 16#64))} := by
  have pc : s.rip + 12#64 + 8#64 + 9#64 = s.rip + 29#64 := by simp [BitVec.add_assoc]
  have xmm := feed_registers s.xmm constantVector (s.readMem128 (keyAddress s))
    (s.readMem128 (keyAddress s + 16#64)) (nonceVector s)
  let a := (s.xmm.set .x4 constantVector).set .x0 (vbinApply .addd (s.xmm.get .x0) constantVector)
  let b := (a.set .x4 (s.readMem128 (keyAddress s))).set .x1
    (vbinApply .addd (a.get .x1) (s.readMem128 (keyAddress s)))
  let c := (b.set .x4 (s.readMem128 (keyAddress s + 16#64))).set .x2
    (vbinApply .addd (b.get .x2) (s.readMem128 (keyAddress s + 16#64)))
  have eq : c = ((feedRows s).set .x3 (s.getXmm .x3)).set .x4 (s.readMem128 (keyAddress s + 16#64)) :=
    xmm
  change ({s with rip := s.rip + 12#64 + 8#64 + 9#64, xmm := c} : Cpu) = _
  rw [pc, eq]

theorem reload_effect (s : Cpu) (live : s.stopped = false)
    (constants : s.readMem128 (s.rip + 0x355#64) = constantVector) :
    execute reloadPrefix s =
      { s with
        rip := s.rip + 29#64
        xmm := ((feedRows s).set .x3 (s.getXmm .x3)).set .x4 (s.readMem128 (keyAddress s + 16#64)) } := by
  have parts : reloadPrefix = (feedPair .x0 (relative 0x34d#64) 8 ++ feedPair .x1 (fromReg .rdi) 4) ++
      feedPair .x2 (fromReg .rdi 16#64) 5 := rfl
  have stable (t : Cpu) (r : XmmReg) (v : BitVec 128) (n : Val) (h : t.stopped = false) :
      (setFedRow t r v n).stopped = false := h
  rw [parts, append_runs, append_runs, feed_constants s live constants, feed_key_low _ (stable _ _ _ _ live),
    feed_key_high _ (stable _ _ _ _ (stable _ _ _ _ live))]
  exact feed_bank s

set_option maxHeartbeats 2100000 in
theorem feed_effect (s : Cpu) (live : s.stopped = false)
    (constants : s.readMem128 (s.rip + 0x355#64) = constantVector) :
    let out := execute feedCode s
    readWords out.xmm = readWords (feedRows s) ∧ out.rip = s.rip + 64#64 ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.stopped = false := by
  let pre := execute reloadPrefix s
  let packed := execute (nonceCode .x4) pre
  have reload : pre = _ := reload_effect s live constants
  have preLive : pre.stopped = false := by rw [reload]; exact live
  have gathered := nonce_effect pre preLive .x4 (by decide)
  change packed.getXmm .x4 = _ ∧ packed.rip = _ ∧ packed.mem = _ ∧ packed.regs = _ ∧
    packed.stopped = _ ∧ _ at gathered
  have seq : execute feedCode s = step ⟨.vbin .addd .x3 .x4, 4⟩ packed := by
    simp only [execute, feedCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [seq, addRows packed gathered.2.2.2.2.1]
  have input : nonceVector pre = nonceVector s := by rw [reload]; rfl
  have x3 : packed.getXmm .x3 = s.getXmm .x3 := by
    rw [gathered.2.2.2.2.2 _ (by decide) (by decide), reload]
    simp [Cpu.getXmm]
  refine ⟨?_, ?_, gathered.2.2.1.trans (by rw [reload]), gathered.2.2.2.1.trans (by rw [reload]),
    gathered.2.2.2.2.1⟩
  · apply Vector.ext
    intro i inRange
    simp only [readWords, Vector.getElem_ofFn]
    let j : Slot := ⟨i, inRange⟩
    change lane (((packed.xmm).set .x3 (vbinApply .addd (packed.getXmm .x3)
      (packed.getXmm .x4))).get (row j)) (Fin.ofNat 4 i) =
      lane ((feedRows s).get (row j)) (Fin.ofNat 4 i)
    rw [gathered.1, input, x3]
    have casesRow : row j = .x0 ∨ row j = .x1 ∨ row j = .x2 ∨ row j = .x3 := by
      have all : ∀ k : Slot, row k = .x0 ∨ row k = .x1 ∨ row k = .x2 ∨ row k = .x3 := by decide +kernel
      exact all j
    have rowValue (r : XmmReg) (a : r ≠ .x3) (b : r ≠ .x4) (c : r ≠ .x5) :
        packed.xmm.get r = (feedRows s).get r := by
      change packed.getXmm r = _
      rw [gathered.2.2.2.2.2 r b c, reload]
      simp [Cpu.getXmm, Xmms.get_set_ne _ .x4 r _ b.symm, Xmms.get_set_ne _ .x3 r _ a.symm]
    rcases casesRow with h | h | h | h
    · simp [h, rowValue .x0 (by decide) (by decide) (by decide)]
    · simp [h, rowValue .x1 (by decide) (by decide) (by decide)]
    · simp [h, rowValue .x2 (by decide) (by decide) (by decide)]
    · simp [h, feedRows, Cpu.getXmm]
  · change packed.rip + 4#64 = _
    rw [gathered.2.1, reload]
    simp [BitVec.add_assoc]

private theorem write64_words (mem : Arm64.Memory) (a : Val) (v : BitVec 64) :
    mem.write64 a v =
      (mem.write32 a (v.extractLsb' 0 32)).write32 (a + 4#64) (v.extractLsb' 32 32) := by
  have e0 : (v.extractLsb' 32 32).extractLsb' 0 8 = v.extractLsb' 32 8 := by bv_kernel
  have e1 : (v.extractLsb' 32 32).extractLsb' 8 8 = v.extractLsb' 40 8 := by bv_kernel
  have e2 : (v.extractLsb' 32 32).extractLsb' 16 8 = v.extractLsb' 48 8 := by bv_kernel
  have e3 : (v.extractLsb' 32 32).extractLsb' 24 8 = v.extractLsb' 56 8 := by bv_kernel
  simp [Arm64.Memory.write64, Arm64.Memory.write32, BitVec.add_assoc, e0, e1, e2, e3]

theorem store128_words (s : Cpu) (addr : Val) (v : BitVec 128) :
    byteView (s.writeMem128 addr v).mem =
      storeWords addr (fun i => v.extractLsb' (32 * i) 32) (byteView s.mem) 4 := by
  simp only [Cpu.writeMem128, Cpu.writeMem, byteView_write64]
  have low0 : (v.setWidth 64).extractLsb' 0 32 = v.extractLsb' 0 32 := by bv_kernel
  have low1 : (v.setWidth 64).extractLsb' 32 32 = v.extractLsb' 32 32 := by bv_kernel
  have high0 : (v.extractLsb' 64 64).extractLsb' 0 32 = v.extractLsb' 64 32 := by bv_kernel
  have high1 : (v.extractLsb' 64 64).extractLsb' 32 32 = v.extractLsb' 96 32 := by bv_kernel
  simp [storeWords, wordAddress, write64_words, BitVec.add_assoc,
    BitVec.setWidth_ushiftRight_eq_extractLsb, low0, low1, high0, high1]

def stored (s : Cpu) : Cpu :=
  let addr := outputAddress s
  let a := s.writeMem128 addr (s.getXmm .x0)
  let b := a.writeMem128 (addr + 16#64) (s.getXmm .x1)
  let c := b.writeMem128 (addr + 32#64) (s.getXmm .x2)
  c.writeMem128 (addr + 48#64) (s.getXmm .x3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem stores_effect (s : Cpu) (live : s.stopped = false) :
    execute stores s = (stored s).setRip (s.rip + 19#64) := by
  have ms : s.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  simp (config := { decide := true }) [stores, execute, step, ms, fromReg, Ea.addr, Ea.offset,
    Op.lockIllegal, VMovKind.aligned, stored, outputAddress, Cpu.setRip, Cpu.stopped,
    Cpu.writeMem128, Cpu.writeMem, Cpu.getReg, Cpu.getXmm, BitVec.add_assoc]

theorem return_effect (s : Cpu) (live : s.stopped = false)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInstr s =
      { s with
        rip := s.mem.readSize .q (s.regs.get .rsp)
        regs := s.regs.set .rsp (s.regs.get .rsp + 8#64) } := by
  simp (config := { decide := true }) [returnInstr, step, live, Cpu.popValue, Cpu.readMem,
    Cpu.getReg, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Value.trunc, Value.writeView, ret]

end Crypto.ChaCha20.X86_64
