import Proofs.Secp256k1LiftX.ARMChain
import Proofs.P256PointLoad.ARMFieldTiming

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view_pc view_sp view_reg)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow checkedFlow operations)

structure SameSite (u w : State) : Prop where
  pc : u.pc = w.pc
  stack : u.sp = w.sp
  output : u.readReg64 .x19 = w.readReg64 .x19
  pool : u.readReg64 .x28 = w.readReg64 .x28
  liveA : u.status = .Running
  liveB : w.status = .Running

structure SameChild (v z : State) : Prop where
  pc : v.pc = z.pc
  stack : v.sp = z.sp
  left : v.readReg64 .x0 = z.readReg64 .x0
  right : v.readReg64 .x1 = z.readReg64 .x1
  table : v.readReg64 .x2 = z.readReg64 .x2
  result : v.readReg64 .x3 = z.readReg64 .x3
  link : v.readReg64 .lr = z.readReg64 .lr

theorem same_site {base : BitVec 64} {i : CallIndex} {s t u v w z : State}
    (same : work s = work t)
    (a : Registers base s u) (b : Registers base t w)
    (pa : u.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : w.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (ea : EnteredCall i base u v) (eb : EnteredCall i base w z) :
    SameSite u w ∧ SameChild v z := by
  have sp : u.sp = w.sp :=
    a.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.stack.symm)
  have result : u.readReg64 .x19 = w.readReg64 .x19 :=
    a.output.trans ((congrArg (fun d => d.point.base) same).trans b.output.symm)
  have x := a.addresses i pa ea
  have y := b.addresses i pb eb
  have operand (o : Operand) : (storage base s).operand o = (storage base t).operand o := by
    cases o <;> simp only [Storage.operand,storage,same]
  exact ⟨⟨pa.trans pb.symm,sp,result,a.pool.trans b.pool.symm,a.live,b.live⟩,
    ea.pc.trans eb.pc.symm, ea.stack.trans (sp.trans eb.stack.symm),
    x.left.trans (by rw [same,y.left]), x.right.trans (by rw [operand,y.right]),
    x.table.trans y.table.symm, x.result.trans (by rw [same,y.result]), ea.link.trans eb.link.symm⟩

theorem SameChild.power {base : BitVec 64} {v z : State} (same : SameChild v z)
    (c d : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base))
    (ca : c.cpu = powerView base v) (cb : d.cpu = powerView base z)
    (ea : Crypto.Secp256k1.ModPow.ARM64.exponentInput c.cpu = LiftX.exponent)
    (eb : Crypto.Secp256k1.ModPow.ARM64.exponentInput d.cpu = LiftX.exponent) : c.trace = d.trace := by
  apply Crypto.Secp256k1.ModPow.ARM64.Invocation.public_trace
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ea.trans eb.symm⟩
  · simpa only [ca, cb, powerView, view_pc] using same.pc
  · simpa only [ca, cb, powerView, view_sp] using same.stack
  · intro r member
    simp only [Crypto.Secp256k1.ModPow.ARM64.entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa only [ca, cb, powerView, view_reg] using same.left
    · simpa only [ca, cb, powerView, view_reg] using same.right
    · simpa only [ca, cb, powerView, view_reg] using same.table
    · simpa only [ca, cb, powerView, view_reg] using same.result
  · simpa only [ca, cb, powerView, view_reg] using same.link

private def parentRegs : List (BitVec 5) := [19, 28]
private def childRegs : List (BitVec 5) := [0, 1, 2, 3, 30]

private theorem parent_public {s t : State} (same : SameSite s t) :
    PublicRegisters parentRegs s t := by
  refine ⟨same.pc, same.stack, ?_⟩
  intro r h
  simp only [parentRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact same.output
  · exact same.pool

private theorem arguments_public {s t : State} (same : SameSite s t) (i : CallIndex)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (callArguments i) s = decodedEvents (callArguments i) t := by
  let flow := fixedRegisters parentRegs (callArguments i)
  have ops : operations flow = callArguments i := by
    rw [show flow = fixedRegisters parentRegs (callArguments i) from rfl, operations, fixedRegisters, List.map_map]
    exact List.map_id _
  have options : ∀ j : CallIndex,
      checkedFlow parentRegs (fixedRegisters parentRegs (callArguments j)) = true ∧
      needsFlags (operations (fixedRegisters parentRegs (callArguments j))) = false := by decide +kernel
  have checked : checkedFlow parentRegs flow = true := (options i).1
  have flagFree : needsFlags (operations flow) = false := (options i).2
  have afterS : (runDecoded (operations flow) s).status = .Running := by
    rw [ops]
    exact (prepare_arguments i s).status.trans liveS
  have afterT : (runDecoded (operations flow) t).status = .Running := by
    rw [ops]
    exact (prepare_arguments i t).status.trans liveT
  have trace := (paired_flow flow (parent_public same)
    (fun impossible => by rw [flagFree] at impossible; contradiction) checked afterS afterT).1
  rwa [ops] at trace

theorem SameSite.entry {s t : State} (same : SameSite s t) (i : CallIndex) :
    entryTrace i s = entryTrace i t := by
  have a := prepare_arguments i s
  have b := prepare_arguments i t
  unfold entryTrace
  refine congrArg₂ List.append (arguments_public same i same.liveA same.liveB) ?_
  have pc := a.pc.trans ((congrArg (fun p => p + 16#64) same.pc).trans b.pc.symm)
  rw [show Crypto.ARM64.Imported.instructionObservation (callInstruction i) (runDecoded (callArguments i) s) =
    Crypto.ARM64.Imported.instructionObservation (callInstruction i) (runDecoded (callArguments i) t) from
    call_observation_public (displacement i) pc (a.stack.trans (same.stack.trans b.stack.symm))]

end Crypto.Secp256k1.LiftX.ARM64
