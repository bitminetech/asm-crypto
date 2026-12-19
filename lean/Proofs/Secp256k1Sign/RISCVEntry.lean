import Proofs.Secp256k1Sign.RISCVFrame
import Proofs.Secp256k1ECDH.RISCVRejected

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

def pointers : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2,
   scalar (.auipc 25 0x2000) 4, scalar (.addi 25 25 0x472) 4]

def prefixCode := ((saveCode ++ pointers) ++ loadInput .key) ++ gate

theorem entry_bytes : span 0 131 = prefixCode := by decide +kernel

def framed (s : CPU) := execute saveCode s
def pointed (s : CPU) := execute pointers (framed s)
def tested (s : CPU) := execute prefixCode s
def rejected (s : CPU) := execute restoreCode (tested s)
def frame (s : CPU) : Region := stackRegion (s.reg 2) 1120
def input (s : CPU) : Region := ⟨s.reg 10, 32⟩
def orderPool (base : Addr) : Region := ⟨base + 0x24b0#64, 32⟩
def inputValue (s : CPU) := digestValue (digestAt s.mem (s.reg 10))

structure Initial (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  frameRead : Readable s.mem (frame s)
  frameWrite : Writable s.mem (frame s)
  keyRead : Readable s.mem (input s)
  tableRead : Readable s.mem (orderPool base)
  frameInput : (frame s).Disjoint (input s)
  frameTable : (frame s).Disjoint (orderPool base)
  orderLiteral : readLimbs s.mem (orderPool base).base = orderWords
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1

theorem framed_outside {base : Addr} {s : CPU} (c : Initial base s)
    (p : Addr) (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 1008 + 104 ≤ (frame s).bytes := by change 1112 ≤ 1120; decide
  have good := regionSlice_valid _ _ _ c.frameRead.valid fit
  have away := caller_outside_delta _ good p
    (fun hit => outside (regionSlice_inside _ _ _ c.frameRead.valid fit p hit))
  have loc : (regionSlice (frame s) 1008 104).base = s.reg 2 - 112#64 := by
    unfold regionSlice frame stackRegion
    bv_omega
  rw [loc] at away
  rw [framed, (save_effect s).2.2]
  exact writeWords_outside _ _ _ 13 p away

private theorem pointer_effect (u : CPU) :
    let t := execute pointers u
    t.pc = u.pc + 14#64 ∧ t.reg 2 = u.reg 2 ∧ t.reg 9 = u.reg 10 ∧
    t.reg 18 = u.reg 11 ∧ t.reg 19 = u.reg 12 ∧ t.reg 25 = u.pc + 0x2478#64 ∧
    t.mem = u.mem := by
  simp (config := {decide := true}) [pointers, execute, scalar, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

structure Pointed (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + 70#64
  stack : t.reg 2 = s.reg 2 - 1120#64
  key : t.reg 9 = s.reg 10
  hash : t.reg 18 = s.reg 11
  output : t.reg 19 = s.reg 12
  table : t.reg 25 = (orderPool base).base
  memory : t.mem = (framed s).mem

attribute [local irreducible] execute framed pointed tested

theorem pointed_effect {base : Addr} {s : CPU} (c : Initial base s) :
    Pointed base s (pointed s) := by
  have regs : (framed s).regs = (s.put 2 (s.reg 2 - 1120#64)).regs := by
    unfold framed
    exact (save_effect s).1
  have pc : (framed s).pc = s.pc + 56#64 := by unfold framed; exact (save_effect s).2.1
  have read (r : Reg) : (framed s).reg r = (s.put 2 (s.reg 2 - 1120#64)).reg r := by
    simp only [CPU.reg, regs]
  obtain ⟨p,sp,k,h,o,n,m⟩ := pointer_effect (framed s)
  unfold pointed
  refine ⟨p.trans ?_, sp.trans ?_, k.trans ?_, h.trans ?_, o.trans ?_, n.trans ?_, m⟩
  all_goals simp (config := {decide := true}) [read, Crypto.RISCV64.reg_put, pc, c.pc, orderPool,
    BitVec.add_assoc]

private theorem original_key {base : Addr} {s u : CPU} (c : Initial base s) (p : Pointed base s u) :
    digestValue (digestAt u.mem (Source.key.address u)) = inputValue s := by
  simp only [Source.address, Source.base, Source.off, p.memory, p.key, BitVec.add_zero,
    show BitVec.ofNat 64 0 = 0#64 from rfl]
  unfold inputValue digestValue digestAt
  change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (framed s).mem (s.reg 10) 32) =
    EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets s.mem (s.reg 10) 32)
  apply congrArg EthLib.Base.ByteOrder.ofBE
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have hit := caller_region_contains_offset (input s) c.keyRead.valid i (List.mem_range.mp hi)
  have hold := framed_outside c _ (fun inside => c.frameInput _ ⟨inside, hit⟩)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ hold)

structure Decision (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + (if valid (inputValue s) then 460#64 else 3100#64)
  status : t.reg 10 = 4#64
  value : (scalarWords t).value = inputValue s
  memory : t.mem = (framed s).mem
  stack : t.reg 2 = s.reg 2 - 1120#64
  key : t.reg 9 = s.reg 10
  hash : t.reg 18 = s.reg 11
  output : t.reg 19 = s.reg 12
  table : t.reg 25 = (orderPool base).base

private theorem on_key {base : Addr} {s u : CPU} (c : Initial base s) (ptr : Pointed base s u) :
    Decision base s (execute gate (execute (loadInput .key) u)) := by
  have held p (inside : (orderPool base).Contains p) :=
    framed_outside c p (fun near => c.frameTable p ⟨near, inside⟩)
  have onTable := read_limbs_on c.tableRead.valid held 0 (by change 32 ≤ 32; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at onTable
  let t := execute (loadInput .key) u
  have h : InputRead .key u t := read_input _ _
  have n : wordsAt t (t.reg 25) = orderWords := by
    change readLimbs t.mem (t.reg 25) = orderWords
    rw [h.memory, ptr.memory, h.saved _ (by decide) (by decide) (by decide) (by decide) (by decide), ptr.table]
    exact onTable.trans c.orderLiteral
  have g := test_scalar t n
  have value : (scalarWords t).value = inputValue s := by
    rw [h.words, digest_words_value, original_key c ptr]
  refine ⟨?_, g.status, ?_, g.memory.trans (h.memory.trans ptr.memory), g.r2.trans ?_,
    g.r9.trans ?_, g.r18.trans ?_, g.r19.trans ?_, g.r25.trans ?_⟩
  · rw [g.pc, value, h.pc, ptr.pc]
    split <;> simp [BitVec.add_assoc]
  · rw [g.words, value]
  all_goals rw [h.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · exact ptr.stack
  · exact ptr.key
  · exact ptr.hash
  · exact ptr.output
  · exact ptr.table

theorem decision {base : Addr} {s : CPU} (c : Initial base s) : Decision base s (tested s) := by
  have d := on_key c (pointed_effect c)
  rw [tested, prefixCode, run_append, run_append, run_append]
  unfold pointed framed at d
  exact d

end Crypto.Secp256k1.Sign.RISCV64
