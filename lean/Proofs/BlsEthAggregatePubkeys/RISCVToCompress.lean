import Proofs.BlsEthAggregatePubkeys.RISCVDecision

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute DataGrants Op scalar)
open Crypto.BlsG1Double (pointValue coordinates readPoint pointRegion)
open Crypto.BlsSkToPk.RISCV64 (point_read)
open Crypto.BlsG1Compress.RISCV64 (point)
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000

theorem compressArgs_events (s : CPU) :
    DataGrants compressArgs s ∧ observations compressArgs s = [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2]] := by
  rw [compressArgs_bytes]
  exact ⟨⟨rfl,rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

theorem success_events (s : CPU) :
    DataGrants success s ∧ observations success s = [[.fetch s.pc 2]] := by
  rw [success_bytes]
  exact ⟨⟨rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

def compressEntry (s : CPU) := Child.compress.entered (execute compressArgs s)
def compressTrace (s : CPU) := observations compressArgs s ++ Child.compress.events (execute compressArgs s)


theorem compress_public {x y : CPU} (pc : x.pc = y.pc) :
    compressTrace x = compressTrace y ∧ (compressTrace x).length = 3 := by
  rw [compressTrace,compressTrace,(compressArgs_events x).2,(compressArgs_events y).2]
  simp [Child.events,observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,(compressArgs_effect x).2.2.2.2,(compressArgs_effect y).2.2.2.2,pc]

variable {s b : Session} {t u : Position}

structure AtCompress (s : Session) (t : Position) : Prop where
  active : Running s t
  pc : t.cpu.pc = compressBase s.cpu.pc
  link : t.cpu.reg 1#5 = s.cpu.pc+46#64
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  output : t.cpu.reg 11#5 = s.cpu.reg 11#5
  input : t.cpu.reg 10#5 = (layoutAt s.cpu).low
  ok : status (list s.cpu) = 0#64
  valid : BlsG1Neg.Valid (point t.cpu)
  value : reference (list s.cpu) = .ok (BlsG1Compress.reference (point t.cpu))
  saved : Saved s t

theorem Selected.to_compress (h : Selected s t) (ok : status (list s.cpu) = 0#64) :
    ∃ u, Route s t (compressTrace (localCPU s t)) u ∧ AtCompress s u := by
  let x := localCPU s t
  have r := h.active.live
  have start : x.pc = s.cpu.pc + 38#64 := by rw [show x.pc = t.cpu.pc from rfl,h.pc,destination,if_pos ok]
  have fst := fragment_replay (fragments s.cpu).2.2.2.1 start r.loaded r.exec (compressArgs_events x).1
  obtain ⟨i,o,m,l,k⟩ := compressArgs_effect x
  have pc : (execute compressArgs x).pc = s.cpu.pc+BitVec.ofNat 64 Child.compress.site := by
    rw [k,start,BitVec.add_assoc];rfl
  have tail := Child.compress.replay pc (fst.keeps_code r.loaded)
    ⟨r.exec.align,by simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm fst.keeps_permissions]
      using r.exec.executable⟩
  obtain ⟨a,c,d,e,f,_,mem,_⟩ := Child.compress.effect _ _ pc
  obtain ⟨u,run,v⟩ := r.retire (fst.append tail)
  have input := (v.reg 10#5).symm.trans (e.trans (i.trans h.stack))
  obtain ⟨p,hit⟩ := accepted (list s.cpu) ok
  have pv := (v.point (mem.trans m)).trans (h.value p hit)
  have valid := compress_point hit pv
  rw [← input,← point_read] at valid
  exact ⟨u,run,h.active.next run,v.pc.symm.trans a,(v.reg _).symm.trans c,
    (v.reg _).symm.trans (d.trans (l.trans h.stack)),(v.reg _).symm.trans (f.trans (o.trans h.output)),
    input,ok,valid.1,valid.2,v.saved (mem.trans m) h.saved⟩

theorem AtCompress.parts (h : AtCompress s t) :
    BlsG1Compress.RISCV64.frame t.cpu = (layoutAt s.cpu).part 1664 1600 ∧
    BlsG1Compress.RISCV64.input t.cpu = (layoutAt s.cpu).part 3264 144 ∧
    BlsG1Compress.RISCV64.output t.cpu = Crypto.BlsEthAggregatePubkeys.RISCV64.output s.cpu := by
  refine ⟨?_,?_,?_⟩
  · rw [BlsG1Compress.RISCV64.frame,h.stack];exact (compress_area s.cpu).symm
  · rw [BlsG1Compress.RISCV64.input,h.input];exact (layoutAt s.cpu).accumulator_eq.symm
  · rw [BlsG1Compress.RISCV64.output,h.output];rfl

end Crypto.BlsEthAggregatePubkeys.RISCV64
