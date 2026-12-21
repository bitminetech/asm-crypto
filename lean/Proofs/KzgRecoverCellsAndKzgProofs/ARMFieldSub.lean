import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformRoots
import Proofs.KzgFft.ARMReturned
import Proofs.KzgRecoverCellsAndKzgProofs.ScalarResult

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Subtract
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (LeafResult)
open EthLib.Cryptography.Bls (Fr)


variable {base : Address}

abbrev Call := Crypto.Kzg.FrSub.ARM64.Invocation

def cost := Crypto.Kzg.FrSub.ARM64.code.length

def out (s : State) := Crypto.Kzg.FrSub.ARM64.execute s

structure Run (j : Call base) (xs : Log) : Prop where
  path : Crypto.Poly1305.ARM64.Replay (Crypto.Kzg.FrSub.ARM64.program base) j.cpu Crypto.Kzg.FrSub.ARM64.code xs (out j.cpu)
  length : xs.length = cost

theorem pair (a b : Call base)
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (right : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (dest : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ xs, Run a xs ∧ Run b xs := by
  obtain ⟨e,p⟩ := Crypto.Kzg.FrSub.ARM64.Quotient.native_path a
  obtain ⟨g,r⟩ := Crypto.Kzg.FrSub.ARM64.Quotient.native_path b
  have same : e = g := by
    apply Crypto.Kzg.FrSub.ARM64.public_trace p r
    refine ⟨a.pc.trans b.pc.symm,stack,?_⟩
    intro i hit
    change i ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact left
    · exact right
    · exact dest
    · exact link
  subst g
  exact ⟨_,⟨p,p.event_count⟩,⟨r,p.event_count⟩⟩

theorem back (a : Call base) : Back a.cpu (out a.cpu) := by
  have r := (Crypto.Kzg.Fft.ARM64.Sub.answer_correct a).1
  have saved := Crypto.Kzg.FrSub.ARM64.Quotient.serial_registers a.cpu
  exact ⟨r.pc,r.stack,r.live,r.dest,r.source,r.count,r.index,r.input,r.output,r.inverse,r.cursor,
    r.root,saved.regs 28#5 (by decide)⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue a.cpu.mem (a.cpu.readReg64 .x0) = encodeValue x)
    (right : residue a.cpu.mem (a.cpu.readReg64 .x1) = encodeValue y) :
    residue (Crypto.Kzg.Fft.ARM64.view (Crypto.Kzg.FrSub.ARM64.execute a.cpu)) (a.cpu.readReg64 .x2) = encodeValue (x-y) ∧
    Outside ⟨a.cpu.readReg64 .x2,32⟩ a.cpu.mem (Crypto.Kzg.Fft.ARM64.view (Crypto.Kzg.FrSub.ARM64.execute a.cpu)) :=
  Scalar.difference (Crypto.Kzg.Fft.ARM64.Sub.answer_correct a).2 left right

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Subtract
