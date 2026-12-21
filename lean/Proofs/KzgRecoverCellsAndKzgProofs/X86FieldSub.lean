import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformRoots
import Proofs.KzgFft.X86Returned
import Proofs.KzgRecoverCellsAndKzgProofs.ScalarResult

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Subtract
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (LeafResult)
open EthLib.Cryptography.Bls (Fr)
open Crypto.X86_64 (byteView)

variable {base : Address}

abbrev Call := Crypto.Kzg.FrSub.X86_64.Invocation

def cost := Crypto.Kzg.FrSub.X86_64.program.length

def out (s : Cpu) := Crypto.Kzg.FrSub.X86_64.run s

structure Run (j : Call base) (xs : Log) : Prop where
  path : Crypto.Kzg.FrSub.X86_64.Replay FrSub.x86Instructions base j.authority j.cpu Crypto.Kzg.FrSub.X86_64.program xs (out j.cpu)
  length : xs.length = cost

theorem pair (a b : Call base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (left : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (right : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (dest : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) :
    ∃ xs, Run a xs ∧ Run b xs := by
  obtain ⟨e,p⟩ := Crypto.Kzg.FrSub.X86_64.Quotient.native_path a
  obtain ⟨g,r⟩ := Crypto.Kzg.FrSub.X86_64.Quotient.native_path b
  have same : e = g := by
    exact Crypto.Kzg.FrSub.X86_64.public_trace p r ⟨a.pc.trans b.pc.symm,fun _ => ⟨left,right⟩,dest,stack⟩ a.pc
  subst g
  exact ⟨_,⟨p,p.event_count⟩,⟨r,p.event_count⟩⟩

theorem back (a : Call base) : Back a.cpu (out a.cpu) := by
  have r := (Crypto.Kzg.Fft.X86_64.Sub.answer_correct a).1
  exact ⟨r.pc,r.stack,r.live,r.dest,r.source,r.count,r.index,r.input,r.output⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue (byteView a.cpu.mem) (a.cpu.regs.get .rdi) = encodeValue x)
    (right : residue (byteView a.cpu.mem) (a.cpu.regs.get .rsi) = encodeValue y) :
    residue (byteView (out a.cpu).mem) (a.cpu.regs.get .rdx) = encodeValue (x-y) ∧
    Outside ⟨a.cpu.regs.get .rdx,32⟩ (byteView a.cpu.mem) (byteView (out a.cpu).mem) :=
  Scalar.difference (Crypto.Kzg.Fft.X86_64.Sub.answer_correct a).2 left right

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Subtract
