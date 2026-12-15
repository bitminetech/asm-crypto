import Proofs.Secp256k1LiftX.X86Chain

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)

structure SameSite (u w : Cpu) : Prop where
  pc : u.rip = w.rip
  stack : u.regs.get .rsp = w.regs.get .rsp
  output : u.regs.get .rbx = w.regs.get .rbx
  pool : u.regs.get .r15 = w.regs.get .r15
  liveA : u.ms = none
  liveB : w.ms = none

structure SameChild (v z : Cpu) : Prop where
  pc : v.rip = z.rip
  stack : v.regs.get .rsp = z.regs.get .rsp
  left : v.regs.get .rdi = z.regs.get .rdi
  right : v.regs.get .rsi = z.regs.get .rsi
  table : v.regs.get .rdx = z.regs.get .rdx
  result : v.regs.get .rcx = z.regs.get .rcx
  link : v.mem.readSize .q (v.regs.get .rsp) = z.mem.readSize .q (z.regs.get .rsp)

theorem same_site {base : BitVec 64} {i : CallIndex} {s t u v w z : Cpu}
    (same : work s = work t)
    (a : Registers base s u) (b : Registers base t w)
    (pa : u.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : w.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (ea : EnteredCall i base u v) (eb : EnteredCall i base w z) :
    SameSite u w ∧ SameChild v z := by
  have sp : u.regs.get .rsp = w.regs.get .rsp :=
    a.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.stack.symm)
  have result : u.regs.get .rbx = w.regs.get .rbx :=
    a.output.trans ((congrArg (fun d => d.point.base) same).trans b.output.symm)
  have x := a.addresses i pa ea
  have y := b.addresses i pb eb
  have operand (o : Operand) : (storage base s).operand o = (storage base t).operand o := by
    cases o <;> simp only [Storage.operand,storage,same]
  exact ⟨⟨pa.trans pb.symm,sp,result,a.pool.trans b.pool.symm,a.live,b.live⟩,
    ea.pc.trans eb.pc.symm, ea.stack.trans ((congrArg (fun p => p - 8#64) sp).trans eb.stack.symm),
    x.left.trans (by rw [same,y.left]), x.right.trans (by rw [operand,y.right]),
    x.table.trans y.table.symm, x.result.trans (by rw [same,y.result]), ea.link.trans eb.link.symm⟩

theorem SameChild.power {base : BitVec 64} {v z : Cpu} (same : SameChild v z)
    (c d : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base))
    (ca : c.cpu = v) (cb : d.cpu = z)
    (ea : Crypto.Secp256k1.ModPow.X86_64.initialExp c.cpu = LiftX.exponent)
    (eb : Crypto.Secp256k1.ModPow.X86_64.initialExp d.cpu = LiftX.exponent) : c.trace = d.trace := by
  apply Crypto.Secp256k1.ModPow.X86_64.Invocation.public_trace
  refine ⟨?_,ea.trans eb.symm,?_⟩
  · rw [ca,cb]; exact ⟨same.stack,same.left,same.right,same.table,same.result⟩
  · rw [ca,cb]; exact same.link

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

private def withArgument (s : Cpu) (reg : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with regs := s.regs.set reg value, rip := s.rip + BitVec.ofNat 64 length }

private theorem move_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (moveArgument dst src) s = withArgument s dst (s.regs.get src) 3 := by
  simp [withArgument, moveArgument, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem address_state (s : Cpu) (dst src : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step (addressArgument dst src off width) s = withArgument s dst (s.regs.get src + off) width := by
  simp [withArgument, addressArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem seven_state (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 0x13b6}, 7⟩ s = withArgument s .rsi (s.rip + 0x13bd#64) 7 := by
  simp [withArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem exponent_state (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 0x13dd}, 7⟩ s = withArgument s .rsi (s.rip + 0x13e4#64) 7 := by
  simp [withArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem move_clean (s : Cpu) (d r : GPR) :
    Image.parent.observes s (moveArgument d r) = some [] := rfl
private theorem address_clean (s : Cpu) (d r : GPR) (off : Val) (w : Nat) :
    Image.parent.observes s (addressArgument d r off w) = some [] := rfl

theorem SameSite.entry {s t : Cpu} (same : SameSite s t) (i : CallIndex) :
    entryTrace i s = entryTrace i t := by
  have a := prepare_arguments i s same.liveA
  have b := prepare_arguments i t same.liveB
  unfold entryTrace
  dsimp only
  rw [a.pc,b.pc,same.pc,a.stack,b.stack,same.stack]
  congr 1
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [callArguments,parentTrace,move_clean,address_clean,move_state,address_state,
      seven_state,exponent_state,withArgument,same.liveA,same.liveB,same.pc] <;> rfl

end Crypto.Secp256k1.LiftX.X86_64
