import Proofs.Secp256k1PublicKey.X86Gate
import Proofs.Secp256k1PublicKey.X86Input
import Proofs.Secp256k1PublicKey.X86Linked
import Proofs.Secp256k1PointMul.X86EntryFrame

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution enteredCaller entered_caller_state execute_append)
open Crypto.Secp256k1.PointMul.X86_64 (saveCode)
open Crypto.P256.PointLoad.X86_64 (Readable Writable limbs moveArgument)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 17000
set_option maxHeartbeats 1400000

def pointerCode : List Instr := [moveArgument .rbx .rdi, moveArgument .rbp .rsi]
def openingCode : List Instr := (saveCode ++ pointerCode) ++ loadKey

def restoreCode : List Instr := Crypto.HMACSHA256.X86_64.returnCode 296#64 7

def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1264
def spills (s : Cpu) : Region := regionSlice (frame s) 1216 48
def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi, 33⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def constants (base : Val) : Region := ⟨base + 0x24a8#64, 368⟩
def inputValue (s : Cpu) := digestValue (digestAt (byteView s.mem) (s.regs.get .rdi))

structure Entry (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackRead : Readable authority (frame s)
  stackWrite : Writable authority (frame s)
  inputRead : Readable authority (input s)
  outputWrite : Writable authority (output s)
  returnRead : Readable authority (returnSlot s)
  tableRead : Readable authority (constants base)
  frameInput : (frame s).Disjoint (input s)
  frameOutput : (frame s).Disjoint (output s)
  frameReturn : (frame s).Disjoint (returnSlot s)
  frameTable : (frame s).Disjoint (constants base)
  inputOutput : (input s).Disjoint (output s)
  outputReturn : (output s).Disjoint (returnSlot s)
  outputTable : (output s).Disjoint (constants base)
  orderLiteral : Crypto.P256.ModAdd.X86_64.readLimbs s.mem ((constants base).base + 104#64) = orderWords
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  rejectTarget : canonical (base + 395#64) = true
  code : ∀ i, loaded ((family base).bytes i) ((family base).address i) s
  executable : ∀ i, CodeAuthority ((family base).bytes i) ((family base).address i) authority

def framed (s : Cpu) := execute saveCode s
def pointed (s : Cpu) := execute pointerCode (framed s)
def entered (s : Cpu) := execute loadKey (pointed s)

theorem opening_bytes : span 0 17 = openingCode := by decide +kernel

theorem spills_base (s : Cpu) : (spills s).base = s.regs.get .rsp - 48#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : Cpu) : Prop where
  regs : t.regs = s.regs.set .rsp (s.regs.get .rsp - 344#64)
  memory : t.mem = pushedMemory s 6
  pc : t.rip = s.rip + 17#64
  live : t.ms = none

theorem framed_effect (s : Cpu) (live : s.ms = none) : Framed s (framed s) := by
  have same : framed s = enteredCaller s 296#64 7 := caller_enter_execution s _ _ live
  have opened := entered_caller_state s 296#64 7
  refine ⟨?_, (congrArg Cpu.mem same).trans opened.2.2.2,
    (congrArg Cpu.rip same).trans opened.2.1, (congrArg Cpu.ms same).trans (opened.1.trans live)⟩
  rw [same, opened.2.2.1, callerStack, BitVec.sub_sub]
  rfl

structure FixedPointers (s t : Cpu) : Prop where
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 6#64
  live : t.ms = none

theorem pointer_effect (s : Cpu) (live : s.ms = none) :
    FixedPointers s (execute pointerCode s) := by
  let first := {s with regs := s.regs.set .rbx (s.regs.get .rdi), rip := s.rip + 3#64}
  have moves : execute pointerCode s = {first with regs := first.regs.set .rbp (first.regs.get .rsi), rip := first.rip + 3#64} := by
    have beginning : step (moveArgument .rbx .rdi) s = first := Crypto.Poly1305.X86_64.move_effect s .rbx .rdi live
    have ending : step (moveArgument .rbp .rsi) first =
        {first with regs := first.regs.set .rbp (first.regs.get .rsi), rip := first.rip + 3#64} :=
      Crypto.Poly1305.X86_64.move_effect first .rbp .rsi live
    change step (moveArgument .rbp .rsi) (step (moveArgument .rbx .rdi) s) = _
    rw [beginning, ending]
  rw [moves]
  constructor <;> simp (config := {decide := true}) [first, live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem framed_outside {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) (p : Val)
    (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have room : 1216 + 48 ≤ (frame s).bytes := by change 1264 ≤ 1264; decide
  have good := regionSlice_valid _ _ _ c.stackWrite.valid room
  have outside := caller_outside_delta (spills s) good p
    (fun inside => away (regionSlice_inside _ _ _ c.stackWrite.valid room p inside))
  rw [spills_base] at outside
  have offset : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := outside
  rw [(framed_effect s c.live).memory, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p offset

structure Entered (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 50#64
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  memory : t.mem = (framed s).mem
  live : t.ms = none
  key : (limbs t).value = inputValue s

theorem enter_native {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) : Entered base s (entered s) := by
  have save := framed_effect s c.live
  have moves : FixedPointers (framed s) (pointed s) := pointer_effect (framed s) save.live
  have read : LoadedKey (pointed s) (entered s) := loaded_limbs (pointed s) moves.live
  have keepInput : (framed s).regs.get .rdi = s.regs.get .rdi := by
    rw [save.regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have keepOutput : (framed s).regs.get .rsi = s.regs.get .rsi := by
    rw [save.regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have keepStack : (framed s).regs.get .rsp = s.regs.get .rsp - 344#64 := by
    rw [save.regs, Regs.get_set_same]
  refine ⟨?_, read.input.trans (moves.input.trans keepInput), read.output.trans (moves.output.trans keepOutput),
    read.stack.trans (moves.stack.trans keepStack), read.memory.trans moves.memory, read.live, ?_⟩
  · rw [read.pc, moves.pc, save.pc, c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [show entered s = execute loadKey (pointed s) from rfl, loaded_key_value _ moves.live,
      moves.input, keepInput, moves.memory]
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

end Crypto.Secp256k1.PublicKey.X86_64
