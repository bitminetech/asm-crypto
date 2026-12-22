import Proofs.Secp256k1Sign.X86Input
import Proofs.Secp256k1ECDH.X86Rejected

namespace Crypto.Secp256k1.Sign.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256.X86_64 (savedOffset restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

open Crypto.X86_64 (byteView_read)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)
open Crypto.Poly1305.X86_64 (callerStack callerEnter caller_enter_execution enteredCaller entered_caller_state execute_append)
open Crypto.P256.PointLoad.X86_64 (Readable Writable limbs moveArgument)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

def saveCode := callerEnter 1016#64 7
def pointers : List Instr :=
  [moveArgument .r12 .rdi, moveArgument .r14 .rdx,
    ⟨.lea .q .r15 {ripRel := true, disp := 0x2122#64}, 7⟩]
def prefixCode := ((saveCode ++ pointers) ++ loadInput .key) ++ gate
def restoreCode := returnCode 1016#64 7

theorem entry_bytes (os) : span os 0 34 = prefixCode := by cases os <;> decide +kernel
theorem closing_bytes (os) : span os 433 8 = restoreCode := by cases os <;> decide +kernel

def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1064
def spills (s : Cpu) : Region := regionSlice (frame s) 1016 48
def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def orderPool (base : Val) : Region := ⟨base + 0x2140#64, 32⟩
def inputValue (s : Cpu) := digestValue (digestAt (byteView s.mem) (s.regs.get .rdi))

structure Initial (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackRead : Readable authority (frame s)
  stackWrite : Writable authority (frame s)
  inputRead : Readable authority (input s)
  returnRead : Readable authority (returnSlot s)
  tableRead : Readable authority (orderPool base)
  frameInput : (frame s).Disjoint (input s)
  frameReturn : (frame s).Disjoint (returnSlot s)
  frameTable : (frame s).Disjoint (orderPool base)
  orderLiteral : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (orderPool base).base = orderWords
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  rejectTarget : canonical (base + 0x8bb#64) = true

def framed (s : Cpu) := execute saveCode s
def pointed (s : Cpu) := execute pointers (framed s)
def tested (s : Cpu) := execute prefixCode s
def rejected (s : Cpu) := execute restoreCode (tested s)

theorem spills_base (s : Cpu) : (spills s).base = s.regs.get .rsp - 48#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : Cpu) : Prop where
  regs : t.regs = s.regs.set .rsp (s.regs.get .rsp - 1064#64)
  memory : t.mem = pushedMemory s 6
  pc : t.rip = s.rip + 17#64
  live : t.ms = none

theorem framed_effect (s : Cpu) (live : s.ms = none) : Framed s (framed s) := by
  have same : framed s = enteredCaller s 1016#64 7 := caller_enter_execution s _ _ live
  have opened := entered_caller_state s 1016#64 7
  refine ⟨?_, (congrArg Cpu.mem same).trans opened.2.2.2,
    (congrArg Cpu.rip same).trans opened.2.1, (congrArg Cpu.ms same).trans (opened.1.trans live)⟩
  rw [same, opened.2.2.1, callerStack, BitVec.sub_sub]
  rfl

theorem framed_outside {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) (p : Val)
    (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have room : 1016 + 48 ≤ (frame s).bytes := by change 1064 ≤ 1064; decide
  have good := regionSlice_valid _ _ _ c.stackWrite.valid room
  have outside := caller_outside_delta (spills s) good p
    (fun inside => away (regionSlice_inside _ _ _ c.stackWrite.valid room p inside))
  rw [spills_base] at outside
  have offset : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := outside
  rw [(framed_effect s c.live).memory, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p offset


structure Pointed (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 30#64
  key : t.regs.get .r12 = s.regs.get .rdi
  hash : t.regs.get .rsi = s.regs.get .rsi
  output : t.regs.get .r14 = s.regs.get .rdx
  table : t.regs.get .r15 = (orderPool base).base
  stack : t.regs.get .rsp = s.regs.get .rsp - 1064#64
  memory : t.mem = (framed s).mem
  live : t.ms = none

private theorem pointer_effect (s : Cpu) (live : s.ms = none) :
    let t := execute pointers s
    t.rip = s.rip + 13#64 ∧ t.regs.get .r12 = s.regs.get .rdi ∧
      t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .r14 = s.regs.get .rdx ∧
      t.regs.get .r15 = s.rip + 0x212f#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp only [pointers, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [moveArgument, X86.step, Cpu.stopped, live, Op.lockIllegal,
    Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Ea.offset, BitVec.add_assoc]

attribute [local irreducible] execute framed pointed tested

theorem pointed_effect {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) :
    Pointed base s (pointed s) := by
  have before := framed_effect s c.live
  obtain ⟨pc,k,h,o,n,sp,m,l⟩ := pointer_effect (framed s) before.live
  unfold pointed
  refine ⟨pc.trans ?_, k.trans ?_, h.trans ?_, o.trans ?_, n.trans ?_, sp.trans ?_, m, l⟩
  all_goals simp (config := {decide := true}) [before.pc, before.regs, c.pc, Regs.get_set_ne,
    Regs.get_set_same, orderPool, BitVec.add_assoc]

private theorem framed_cells {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s)
    (p : Val) (apart : ¬(frame s).Contains p) :
    (byteView (framed s).mem).cells p = (byteView s.mem).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, framed_outside c p apart]

theorem pointed_order {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (ptr : Pointed base s u) : modulusWordsAt u = orderWords := by
  have held p (inside : (orderPool base).Contains p) :=
    framed_cells c p (fun near => c.frameTable p ⟨near, inside⟩)
  have onTable := read_limbs_on c.tableRead.valid held 0 (by change 32 ≤ 32; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at onTable
  unfold modulusWordsAt
  rw [ptr.memory, ptr.table]
  simp only [byteView_read64]
  exact onTable.trans c.orderLiteral

theorem original_key {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (ptr : Pointed base s u) : digestValue (digestAt (byteView u.mem) (Source.key.address u)) = inputValue s := by
  simp only [Source.address, Source.base, Source.off, ptr.key, ptr.memory, show (0 : Val) = 0#64 from rfl,
    BitVec.add_zero]
  unfold inputValue digestValue digestAt
  change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (byteView (framed s).mem) (s.regs.get .rdi) 32) =
    EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (byteView s.mem) (s.regs.get .rdi) 32)
  apply congrArg EthLib.Base.ByteOrder.ofBE
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have hit := caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
  have preserved := framed_outside c _ (fun inside => c.frameInput _ ⟨inside, hit⟩)
  simp only [byteView_read]
  exact congrArg UInt8.ofBitVec preserved

structure Decision (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if valid (inputValue s) then 117#64 else 0x8bb#64)
  status : t.regs.get .rax = 4#64
  value : (limbs t).value = inputValue s
  memory : t.mem = (framed s).mem
  stack : t.regs.get .rsp = s.regs.get .rsp - 1064#64
  live : t.ms = none
  key : t.regs.get .r12 = s.regs.get .rdi
  hash : t.regs.get .rsi = s.regs.get .rsi
  output : t.regs.get .r14 = s.regs.get .rdx
  table : t.regs.get .r15 = (orderPool base).base

private theorem on_key {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (ptr : Pointed base s u) : Decision base s (execute gate (execute (loadInput .key) u)) := by
  have h := read_input .key u ptr.live
  have g := test_scalar _ h.live (h.table.trans (pointed_order c ptr))
    (by rw [h.pc, ptr.pc, BitVec.add_assoc, BitVec.add_assoc]; exact c.rejectTarget)
  have value : (limbs (execute (loadInput .key) u)).value = inputValue s := by
    rw [h.words, digest_words_value, original_key c ptr]
  refine ⟨?_, g.status, ?_, g.memory.trans (h.memory.trans ptr.memory), ?_, g.live, ?_, ?_, ?_, ?_⟩
  · rw [g.pc, value, h.pc, ptr.pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · have stable : limbs (execute gate (execute (loadInput .key) u)) = limbs (execute (loadInput .key) u) := by
      simp (config := {decide := true}) [limbs, g.saved]
    rw [stable, value]
  all_goals simp (config := {decide := true}) [g.saved, h.saved, ptr.key, ptr.hash, ptr.stack, ptr.table, ptr.output]

theorem decision {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) :
    Decision base s (tested s) := by
  have dec := on_key c (pointed_effect c)
  rw [tested, prefixCode, execute_append, execute_append, execute_append]
  unfold pointed framed at dec
  exact dec

end Crypto.Secp256k1.Sign.X86_64
