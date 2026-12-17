import Proofs.BlsG2Uncompress.X86HeaderPair

set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

def callerEncoded (s : Cpu) := ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rdi)
def callerHeaderState (s : Cpu) := step readHeader (execute capture s)

structure Start (fast : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 0#64
  live : s.ms = none
  image : loaded (instructions fast) base s
  entry : CodeAuthority (instructions fast) base rights
  grants : DataGrants rights capture s
  read : X86.canonical (s.regs.get .rdi) = true ∧ rights.readable (s.regs.get .rdi)
  outside : ∀ j < 96, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j - savedBase s).toNat

structure Started (fast : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 0x1b#64
  live : t.ms = none
  image : loaded (instructions fast) base t
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 456#64
  memory : t.mem = pushedMemory s 6
  data : inputBytes t = callerEncoded s
  header : t.regs.get .r12 = (headerByte t).zeroExtend 64

theorem Start.data (c : Start fast base ra s) :
    inputBytes (execute capture s) = callerEncoded s := by
  rw [inputBytes, (capture_effect s c.live).input, capture_input_bytes _ c.live _ c.outside]
  rfl

theorem Start.ready (c : Start fast base ra s)
    (state : Captured s (execute capture s)) (image : loaded (instructions fast) base (execute capture s))
    (h : HeaderRead (execute capture s) t) : Started fast base s t := by
  have input : t.regs.get .rbx = (execute capture s).regs.get .rbx := by
    rw [h.registers]; simp [Regs.get_set_ne]
  have same : inputBytes t = inputBytes (execute capture s) := by
    rw [inputBytes, inputBytes, h.memory, input]
  refine ⟨?_, h.live, ?_, input.trans state.input, ?_, ?_, h.memory.trans state.memory, same.trans c.data, ?_⟩
  · rw [h.pc, state.pc, c.pc, BitVec.add_zero, BitVec.add_assoc]; rfl
  · intro i inside
    change UInt8.ofBitVec (t.mem.read _) = _
    rw [h.memory]
    exact image i inside
  · rw [h.registers]
    simp [Regs.get_set_ne, state.output]
  · rw [h.registers]
    simp [Regs.get_set_ne, state.stack]
  · rw [header_load_value _ h, headerByte, headerByte, same]

theorem paired_start (ca : Start fast base ra a) (cb : Start fast base rb b)
    (input : a.regs.get .rdi = b.regs.get .rdi) (output : a.regs.get .rsi = b.regs.get .rsi)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (data : callerEncoded a = callerEncoded b)
    (invalid : X86.canonical (base + 0x5c3#64) = true) (finite : X86.canonical (base + 0x1b6#64) = true) :
    ∃ ev, LinkedReplay (profileWrapperFamily fast base) ra a ev (callerHeaderState a) ∧
      LinkedReplay (profileWrapperFamily fast base) rb b ev (callerHeaderState b) ∧
      ev.length = 10 ∧ Started fast base a (callerHeaderState a) ∧ Started fast base b (callerHeaderState b) ∧
      HeaderPair fast base ra rb (callerHeaderState a) (callerHeaderState b) := by
  obtain ⟨_, pa, pb, ha, hb, ia, ib, n⟩ := profile_paired_capture_linked fast a b ca.pc cb.pc
    ca.image cb.image ca.entry cb.entry ca.live cb.live stack ca.grants cb.grants
  have byte (s : Cpu) : s.mem.readSize .b (s.regs.get .rbx) = (headerByte s).zeroExtend 64 := by
    rw [header_byte]
    simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]
  obtain ⟨_, qa, qb, xa, xb, _, m⟩ := profile_paired_header_load fast (execute capture a) (execute capture b)
    (by rw [ha.pc, ca.pc, BitVec.add_zero]) (by rw [hb.pc, cb.pc, BitVec.add_zero])
    ia ib ca.entry cb.entry ha.live hb.live (by rw [ha.input, hb.input, input])
    (by rw [byte, byte, headerByte, headerByte, ca.data, cb.data, data])
    (by rw [ha.input]; exact ca.read) (by rw [hb.input]; exact cb.read)
  have ta := ca.ready ha ia xa
  have tb := cb.ready hb ib xb
  refine ⟨_, pa.append qa, pb.append qb, ?_, ta, tb,
    ⟨⟨ta.pc, tb.pc, ta.image, tb.image, ta.live, tb.live, ?_, ?_⟩, ca.entry, cb.entry, invalid, finite,
      ta.data.trans (data.trans tb.data.symm), ta.header, tb.header⟩⟩
  · rw [List.length_append, n, m]
  · rw [callerHeaderState, callerHeaderState, ta.stack, tb.stack, stack]
  · rw [callerHeaderState, callerHeaderState, ta.output, tb.output, output]

#print axioms Start.data
#print axioms Start.ready
#print axioms paired_start

end Crypto.BlsG2Uncompress.X86_64
