import Proofs.Secp256k1LiftX.X86Native
import Proofs.Secp256k1ECDH.Agreement
import Proofs.Secp256k1PointAdd.X86Invocation
import Proofs.Secp256k1ECDH.X86Gate
import Proofs.Secp256k1ECDH.X86Input
import Proofs.Secp256k1ECDH.X86Linked
import Proofs.Secp256k1PointMul.X86EntryFrame

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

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

open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (addressArgument)
def pointerCode : List Instr := [moveArgument .r12 .rdi,moveArgument .rbx .rsi,moveArgument .rbp .rdx,
  addressArgument .rsi .rsp 32 5,moveArgument .rdi .r12]
def openingCode : List Instr := saveCode ++ pointerCode
def restoreCode : List Instr := Crypto.HMACSHA256.X86_64.returnCode 296#64 7
def callLoad : Instr := ⟨.call (.rel 3753#64),5⟩
def peerGate : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 251#64,6⟩]

def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1264
def spills (s : Cpu) : Region := regionSlice (frame s) 1216 48
def peerInput (s : Cpu) : Region := ⟨s.regs.get .rdi, 33⟩
def input (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rdx, 33⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def constants (base : Val) : Region := ⟨base + 0x2228#64, 400⟩
def inputValue (s : Cpu) := digestValue (digestAt (byteView s.mem) (s.regs.get .rsi))

structure Initial (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackRead : Readable authority (frame s)
  stackWrite : Writable authority (frame s)
  peerRead : Readable authority (peerInput s)
  framePeer : (frame s).Disjoint (peerInput s)
  outputPeer : (output s).Disjoint (peerInput s)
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
  rejectTarget : canonical (base + 299#64) = true
  code : ∀ i, loaded ((family base).bytes i) ((family base).address i) s
  executable : ∀ i, CodeAuthority ((family base).bytes i) ((family base).address i) authority

def framed (s : Cpu) := execute saveCode s
def pointed (s : Cpu) := execute pointerCode (framed s)
def loadStart (s : Cpu) := step callLoad (pointed s)

theorem opening_bytes : span 0 12 = openingCode ∧ span 12 1 = [callLoad] ∧ span 13 2 = peerGate := by
  decide +kernel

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

theorem framed_outside {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) (p : Val)
    (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have room : 1216 + 48 ≤ (frame s).bytes := by change 1264 ≤ 1264; decide
  have good := regionSlice_valid _ _ _ c.stackWrite.valid room
  have outside := caller_outside_delta (spills s) good p
    (fun inside => away (regionSlice_inside _ _ _ c.stackWrite.valid room p inside))
  rw [spills_base] at outside
  have offset : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := outside
  rw [(framed_effect s c.live).memory, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p offset

def initialKey (s : Cpu) := LiftX.bytesAt (byteView s.mem) (s.regs.get .rdi)

class Prefix (s : Cpu) where
  state : Cpu
  events : List Event
  point : PointMul.Point

def entered (s : Cpu) [Prefix s] := Prefix.state (s := s)
def prefixEvents (s : Cpu) [Prefix s] := Prefix.events (s := s)
def peerPoint (s : Cpu) [Prefix s] := Prefix.point (s := s)

structure Entered (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 75#64
  input : t.regs.get .rbx = s.regs.get .rsi
  output : t.regs.get .rbp = s.regs.get .rdx
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  live : t.ms = none
  key : (limbs t).value = inputValue s
  outside : ∀ p, ¬(frame s).Contains p → t.mem.read p = s.mem.read p
  spills : ∀ p, (Crypto.Secp256k1.ECDH.X86_64.spills s).Contains p → t.mem.read p = (framed s).mem.read p
  saved : ∀ i : Fin 6, t.mem.readSize .q ((Crypto.Secp256k1.ECDH.X86_64.spills s).base +
    BitVec.ofNat 64 (8 * (5 - i.val))) = s.regs.get (savedReg i)

structure Entry (base : Val) (a : Authority) (s : Cpu) [Prefix s] : Prop extends Initial base a s where
  path : LinkedReplay (family base) a s (prefixEvents s) (entered s)
  facts : Entered base s (entered s)
  count : (prefixEvents s).length ≤ LiftX.X86_64.stepBound + 32
  peer : basePoint (initialKey s) = some (peerPoint s)
  point : PointAdd.X86_64.pointAt (entered s) ((frame s).base + 952#64) =
    PointAdd.X86_64.residues (peerPoint s)

theorem enter_native {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) :
    Entered base s (entered s) := c.facts

theorem entry_replay {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) :
    LinkedReplay (family base) a s (prefixEvents s) (entered s) := c.path

end Crypto.Secp256k1.ECDH.X86_64
