import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.X86Round
import Proofs.ChaCha20.BlockMemory
import Proofs.X86_64.Memory64

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

def keyAddress (s : Cpu) : Val := s.regs.get .rdi
def nonceAddress (s : Cpu) : Val := s.regs.get .rdx
def outputAddress (s : Cpu) : Val := s.regs.get .rcx
def blockCounter (s : Cpu) : BitVec 32 := (s.regs.get .rsi).setWidth 32

def constantVector : BitVec 128 := 0x6b20657479622d323320646e61707865#128

def fromReg (reg : GPR) (disp : Val := 0#64) : Ea := { base := some reg, disp := disp }

def relative (disp : Val) : Ea := { ripRel := true, disp := disp }

def nonceCode (dst : XmmReg) : List Instr :=
  [⟨.vmovg true .d dst .rsi, 4⟩,
   ⟨.vmovgld .q .x5 (fromReg .rdx), 4⟩,
   ⟨.vshiftdq true .x5 4#8, 5⟩,
   ⟨.vbin .or dst .x5, 4⟩,
   ⟨.vmovgld .d .x5 (fromReg .rdx 8#64), 5⟩,
   ⟨.vshiftdq true .x5 12#8, 5⟩,
   ⟨.vbin .or dst .x5, 4⟩]

def loadPrefix : List Instr :=
  [⟨.vload .dqu .x0 (relative 0x478#64), 8⟩, ⟨.vload .dqu .x1 (fromReg .rdi), 4⟩,
   ⟨.vload .dqu .x2 (fromReg .rdi 16#64), 5⟩]

def beginRounds : Instr := ⟨.mov .d (.reg .rax) (.imm 10#64), 5⟩

def setupCode : List Instr := loadPrefix ++ nonceCode .x3 ++ [beginRounds]

set_option maxHeartbeats 6500000 in
theorem initialize_decoded :
    (blockCode.map fun code => (code.filter fun (off, _) => off < roundStart).map Prod.snd) =
      some setupCode := by decide +kernel

def lanePair (x y : BitVec 64) : BitVec 128 := x ++ y

def nonceVector (s : Cpu) : BitVec 128 :=
  (byteView s.mem).read32 (nonceAddress s + 8#64) ++
    (byteView s.mem).read64 (nonceAddress s) ++ blockCounter s

@[simp] theorem readMem128_reference (s : Cpu) (a : Val) :
    s.readMem128 a = lanePair ((byteView s.mem).read64 (a + 8#64)) ((byteView s.mem).read64 a) := by
  simp only [Cpu.readMem128, Cpu.readMem, byteView_read64, lanePair]
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]
  rfl

private theorem byteView_read32 (s : Cpu) (a : Val) :
    (s.readMem .d a).setWidth 32 = (byteView s.mem).read32 a := by
  exact Crypto.X86_64.byteView_read32 s.mem a

private theorem nonce_pack (ctr : BitVec 64) (first : BitVec 64) (last : BitVec 32) :
    (ctr.setWidth 128 &&& Size.d.mask.setWidth 128 ||| (first.setWidth 128 <<< (32 : Nat))) |||
      (last.setWidth 128 <<< (96 : Nat)) = last ++ first ++ ctr.setWidth 32 := by
  have low : ctr.setWidth 128 &&& Size.d.mask.setWidth 128 = (ctr.setWidth 32).setWidth 128 := by
    simp only [Size.mask, Size.bits]
    bv_kernel
  rw [low]
  have packed : (last ++ first ++ ctr.setWidth 32).setWidth 128 =
      (last.setWidth 128 <<< (96 : Nat)) ||| (first.setWidth 128 <<< (32 : Nat)) |||
        (ctr.setWidth 32).setWidth 128 :=
    BitVec.setWidth_append_append_eq_shiftLeft_setWidth_or
  rw [BitVec.setWidth_eq] at packed
  rw [packed]
  generalize (ctr.setWidth 32).setWidth 128 = a
  generalize (first.setWidth 128 <<< (32 : Nat)) = b
  generalize (last.setWidth 128 <<< (96 : Nat)) = c
  rw [BitVec.or_comm (a ||| b) c, BitVec.or_comm a b, ← BitVec.or_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem nonce_effect (s : Cpu) (live : s.stopped = false) (d : XmmReg) (separate : d ≠ .x5) :
    let out := execute (nonceCode d) s
    out.getXmm d = nonceVector s ∧
    out.rip = s.rip + 31#64 ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
    out.stopped = false ∧
    (∀ r : XmmReg, r ≠ d → r ≠ .x5 → out.getXmm r = s.getXmm r) := by
  have ms : s.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  have computation :
      let out := execute (nonceCode d) s
      out.getXmm d = nonceVector s ∧ out.rip = s.rip + 31#64 ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.stopped = false := by
    simp (config := { decide := true }) [execute, nonceCode, step, Cpu.stopped, ms, Op.lockIllegal,
      Cpu.setRip, Cpu.setXmm, Cpu.getXmm, Cpu.getReg, Cpu.readMem, fromReg, Ea.addr, Ea.offset,
      VMovKind.aligned, vshiftdqApply, vbinFlags, VBinKind.isMinMax, vbinApply,
      Value.trunc, Xmms.get_set_ne _ d .x5 _ separate,
      Xmms.get_set_ne _ .x5 d _ (Ne.symm separate), BitVec.add_assoc, nonceVector, blockCounter,
      nonceAddress, ← byteView_read32 s, byteView_read64, nonce_pack]
  refine ⟨computation.1, computation.2.1, computation.2.2.1,
    computation.2.2.2.1, computation.2.2.2.2, ?_⟩
  intro r h1 h2
  simp (config := { decide := true }) [execute, nonceCode, step, Cpu.stopped, ms, Op.lockIllegal,
    Cpu.setRip, Cpu.setXmm, Cpu.getXmm, VMovKind.aligned, vbinFlags, VBinKind.isMinMax,
    Xmms.get_set_ne _ d r _ h1.symm, Xmms.get_set_ne _ .x5 r _ h2.symm]

private theorem prefix_effect (s : Cpu) (live : s.stopped = false) :
    execute loadPrefix s =
      {s with
        rip := s.rip + 17#64
        xmm := ((s.xmm.set .x0 (s.readMem128 (s.rip + 0x480#64))).set .x1
          (s.readMem128 (keyAddress s))).set .x2 (s.readMem128 (keyAddress s + 16#64))} := by
  have ms : s.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  simp (config := { decide := true }) [loadPrefix, execute, step, Cpu.stopped, ms, fromReg, relative,
    Ea.addr, Ea.offset, Op.lockIllegal, VMovKind.aligned, Cpu.setRip, Cpu.setXmm, keyAddress,
    BitVec.add_assoc, Cpu.getReg]

private theorem start_effect (s : Cpu) (live : s.stopped = false) :
    step beginRounds s = {s with regs := s.regs.set .rax 10#64, rip := s.rip + 5#64} := by
  simp (config := { decide := true }) [beginRounds, step, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc, Size.mask, Size.bits]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem setup_effect (s : Cpu) (live : s.stopped = false)
    (contents : s.readMem128 (s.rip + 0x480#64) = constantVector) :
    let out := execute setupCode s
    out.getXmm .x0 = constantVector ∧ out.getXmm .x1 = s.readMem128 (keyAddress s) ∧
    out.getXmm .x2 = s.readMem128 (keyAddress s + 16#64) ∧ out.getXmm .x3 = nonceVector s ∧
    out.rip = s.rip + 53#64 ∧
    out.regs = s.regs.set .rax 10#64 ∧ out.stopped = false ∧ out.mem = s.mem := by
  let start := execute loadPrefix s
  let gathered := execute (nonceCode .x3) start
  have pfx := prefix_effect s live
  change start = _ at pfx
  have startLive : start.stopped = false := by rw [pfx]; exact live
  have effect := nonce_effect start startLive .x3 (by decide)
  change gathered.getXmm .x3 = _ ∧ gathered.rip = _ ∧ gathered.mem = _ ∧
    gathered.regs = _ ∧ gathered.stopped = _ ∧ _ at effect
  simp only [setupCode, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change
    let out := step beginRounds gathered
    out.getXmm .x0 = _ ∧ out.getXmm .x1 = _ ∧ out.getXmm .x2 = _ ∧ out.getXmm .x3 = _ ∧
      out.rip = _ ∧ out.regs = _ ∧ out.stopped = _ ∧ out.mem = _
  rw [start_effect _ effect.2.2.2.2.1]
  have preserved := effect.2.2.2.2.2
  have n : nonceVector start = nonceVector s := by rw [pfx]; rfl
  refine ⟨?_, ?_, ?_, effect.1.trans n, ?_, ?_, effect.2.2.2.2.1, ?_⟩
  · change gathered.getXmm .x0 = constantVector
    rw [preserved _ (by decide) (by decide), pfx]
    simpa [Cpu.getXmm] using contents
  · change gathered.getXmm .x1 = _
    rw [preserved _ (by decide) (by decide), pfx]
    simp (config := { decide := true }) [Cpu.getXmm]
  · change gathered.getXmm .x2 = _
    rw [preserved _ (by decide) (by decide), pfx]
    simp [Cpu.getXmm]
  · change gathered.rip + 5#64 = _
    rw [effect.2.1, pfx]
    simp [BitVec.add_assoc]
  · change gathered.regs.set .rax 10#64 = _
    rw [effect.2.2.2.1, pfx]
  · change gathered.mem = _
    rw [effect.2.2.1, pfx]

end Crypto.ChaCha20.X86_64
