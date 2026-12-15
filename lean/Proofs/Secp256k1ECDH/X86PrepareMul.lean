import Proofs.Secp256k1ECDH.X86Setup
import Proofs.Secp256k1PointMul.X86EntryLocal

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append writeWord)
open Crypto.Secp256k1.PointAdd.X86_64 (copies Copied copy_prefix source destination copyAt)
open Crypto.Secp256k1.PointMul.X86_64 (copy_grants)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def mulPrepared (s : Cpu) [Prefix s] := execute storeScalar (tested s)
theorem setup_native_shape (s : Cpu) [Prefix s] : execute setupMul (tested s) = mulPrepared s := rfl

theorem local_address {s t : Cpu} (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (off : Nat) :
    t.regs.get .rsp + BitVec.ofNat 64 off = (frame s).base + BitVec.ofNat 64 (920 + off) := by
  unfold frame stackRegion
  rw [stack, BitVec.ofNat_add]
  bv_omega

structure Setup (base : Val) (s : Cpu) [Prefix s] : Prop where
  scalar : ScalarStored (tested s) (mulPrepared s)
  scalarSP : (tested s).regs.get .rsp = s.regs.get .rsp - 344#64
  stack : (mulPrepared s).regs.get .rsp = s.regs.get .rsp - 344#64
  pc : (mulPrepared s).rip = base + 162#64
  output : (mulPrepared s).regs.get .rbp = s.regs.get .rdx
  live : (mulPrepared s).ms = none

theorem prepare_mul {base : Val} {s : Cpu} {a : Authority} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) : Setup base s := by
  have enter := enter_native c
  have g := native_gate c
  have scalar : ScalarStored (tested s) (mulPrepared s) := scalar_stored (tested s) g.live
  have sp := g.stack.trans enter.stack
  refine ⟨scalar,sp,?_,?_,?_,scalar.live⟩
  · rw [scalar.regs]; exact sp
  · rw [scalar.pc,accepted_pc c yes,BitVec.add_assoc]; rfl
  · rw [scalar.regs,g.output,enter.output]

end Crypto.Secp256k1.ECDH.X86_64
