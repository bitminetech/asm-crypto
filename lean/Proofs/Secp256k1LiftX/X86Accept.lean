import Proofs.Secp256k1LiftX.X86Route

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 300000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (data_grants_of_events dataEvents)

private def cleared (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64}

private theorem clear_result (s : Cpu) (live : s.ms = none) :
    execute [successStatus] s = cleared s := by
  change step successStatus s = _
  simp [successStatus, cleared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc,
    show Size.d.mask = 0xffffffff#64 from rfl]

theorem Invocation.accept {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace known}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u known)
    (site : u.rip = base + 558#64) :
    let v := execute [successStatus] u
    LinkedReplay (family base) a u (phaseTrace .success u) v ∧ Engine base s v known ∧
      v.regs.get .rax = 0#64 ∧ v.rip = base + 563#64 := by
  let v := execute [successStatus] u
  have effect : v.mem = u.mem ∧ v.regs.get .rax = 0#64 ∧ v.rip = u.rip + 5#64 ∧
      v.regs.get .rsp = u.regs.get .rsp ∧ v.regs.get .rbp = u.regs.get .rbp ∧ v.regs.get .rbx = u.regs.get .rbx ∧
      v.regs.get .r15 = u.regs.get .r15 ∧ v.regs.get .r12 = u.regs.get .r12 ∧ v.ms = none := by
    unfold v
    rw [clear_result u e.regs.live]
    simp (config := {decide := true}) [cleared,Regs.get_set_ne,Regs.get_set_same,e.regs.live]
  obtain ⟨memory,status,next,stack,input,output,pool,tag,live⟩ := effect
  have frame : Engine base s v known :=
    ⟨⟨stack.trans e.regs.stack,input.trans e.regs.input,output.trans e.regs.output,pool.trans e.regs.pool,
      tag.trans e.regs.tag,live⟩, by rw [memory]; exact e.frame, by rw [memory]; exact e.holds⟩
  have ending : v.rip = base + 563#64 := by rw [next,site,BitVec.add_assoc]; rfl
  have g : Crypto.Poly1305.X86_64.DataGrants a [successStatus] u :=
    data_grants_of_events (show dataEvents [successStatus] u = some [] from rfl) (by simp)
  exact ⟨c.block path comparison_image.2 site g live,frame,status,ending⟩

end Crypto.Secp256k1.LiftX.X86_64
