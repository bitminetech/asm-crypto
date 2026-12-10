import Proofs.BlsG1Add.RISCVStandardPredicates
import Proofs.BlsG1Add.RISCVStandardFront

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsFp12Conjugate (slice)

def scanned (s : CPU) := probeResult .firstZero (probeResult .secondZero (probeResult .sameU (probeResult .sameS s)))

def probeTrace (p : Probe) (s : CPU) :=
  observations p.setup s ++ scanTrace p.compare (runDecoded p.setup s) 6 ++
    observations p.finish (scanLoop p.compare (runDecoded p.setup s) 6)

def scanTraceAll (s : CPU) :=
  let a := probeResult .sameS s
  let b := probeResult .sameU a
  let c := probeResult .secondZero b
  probeTrace .sameS s ++ probeTrace .sameU a ++ probeTrace .secondZero b ++ probeTrace .firstZero c

structure PublicProbe (s t : CPU) : Prop where
  first : t.reg 10#5 = s.reg 10#5
  second : t.reg 11#5 = s.reg 11#5
  result : t.reg 12#5 = s.reg 12#5
  work : t.reg 13#5 = s.reg 13#5
  stack : t.reg 2#5 = s.reg 2#5
  link : t.reg 1#5 = s.reg 1#5
  mem : t.mem = s.mem

private theorem preserved_probe (p : Probe) (s : CPU) : PublicProbe s (probeResult p s) := by
  have eff := probe_effect p s
  have safes (r : Reg) (rf : r ≠ p.flag) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5)
      (d : r ≠ 28#5) (e : r ≠ 29#5) (f : r ≠ 30#5) := eff.stable r rf a b c d e f
  exact ⟨safes 10#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 11#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 12#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 13#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 2#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    safes 1#5 (by cases p <;> decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),eff.memory⟩

private theorem PublicProbe.trans {s t u : CPU} (a : PublicProbe s t) (b : PublicProbe t u) : PublicProbe s u :=
  ⟨b.first.trans a.first,b.second.trans a.second,b.result.trans a.result,b.work.trans a.work,
    b.stack.trans a.stack,b.link.trans a.link,b.mem.trans a.mem⟩

private theorem PublicProbe.left {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.left t = p.left s := by
  cases p <;> simp [Probe.left,Probe.operands,a.first,a.second,a.work]

private theorem PublicProbe.right {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.right t = p.right s := by
  cases p <;> simp [Probe.right,Probe.operands,a.first,a.second,a.work]

private theorem PublicProbe.answer {s t : CPU} (a : PublicProbe s t) (p : Probe) : p.answer t = p.answer s := by
  simp only [Probe.answer,a.mem,a.left,a.right]

private theorem PublicProbe.rights {s t : CPU} (a : PublicProbe s t) (p : Probe) (r : ProbeRights p s) :
    ProbeRights p t := by
  exact ⟨fun i => by rw [a.left,a.mem]; exact r.left i,
    fun c i => by rw [a.right,a.mem]; exact r.right c i⟩

private theorem rhs (p : Probe) (s : CPU) : (probeResult p s).pc =
    s.pc+BitVec.ofNat 64 (p.resume-p.offset) := (probe_effect p s).pc

theorem run_probes {initial s : CPU} (placed : Placed initial s) (pc : s.pc = Image.selector.addr initial+6#64)
    (rights : ∀ probe, ProbeRights probe s) :
    Path initial s (scanTraceAll s) (scanned s) ∧ PublicProbe s (scanned s) ∧
      (scanned s).pc = Image.selector.addr initial+162#64 ∧
      Masks (scanned s) (Probe.firstZero.answer s) (Probe.secondZero.answer s) (Probe.sameU.answer s) (Probe.sameS.answer s) := by
  let a := probeResult .sameS s
  let b := probeResult .sameU a
  let c := probeResult .secondZero b
  let d := probeResult .firstZero c
  have p := probe_effect .sameS s
  have q := probe_effect .sameU a
  have r := probe_effect .secondZero b
  have f := probe_effect .firstZero c
  have pa : PublicProbe s a := preserved_probe .sameS s
  have pb : PublicProbe s b := pa.trans (preserved_probe .sameU a)
  have pc' : PublicProbe s c := pb.trans (preserved_probe .secondZero b)
  have pd : PublicProbe s d := pc'.trans (preserved_probe .firstZero c)
  have pos1 : a.pc = Image.selector.addr initial+BitVec.ofNat 64 Probe.sameU.offset :=
    by rw [p.pc,pc,BitVec.add_assoc]; rfl
  have pos2 : b.pc = Image.selector.addr initial+BitVec.ofNat 64 Probe.secondZero.offset := by
    have now : b.pc = a.pc+46#64 := q.pc
    rw [now,pos1]
    simp [Probe.offset,BitVec.add_assoc]
  have pos3 : c.pc = Image.selector.addr initial+BitVec.ofNat 64 Probe.firstZero.offset := by
    have now : c.pc = b.pc+32#64 := r.pc
    rw [now,pos2]
    simp [Probe.offset,BitVec.add_assoc]
  have pos4 : d.pc = Image.selector.addr initial+162#64 := by
    have now : d.pc = c.pc+32#64 := f.pc
    rw [now,pos3]
    simp [Probe.offset,BitVec.add_assoc]
  have s1 := run_probe .sameS placed (by simpa [Probe.offset] using pc) (rights .sameS)
  have s2 := run_probe .sameU (s1.keeps_placed placed) pos1 (pa.rights .sameU (rights .sameU))
  have s3 := run_probe .secondZero (s2.keeps_placed (s1.keeps_placed placed)) pos2 (pb.rights .secondZero (rights .secondZero))
  have s4 := run_probe .firstZero (s3.keeps_placed (s2.keeps_placed (s1.keeps_placed placed))) pos3 (pc'.rights .firstZero (rights .firstZero))
  have h1 : d.reg 17#5 = mask (Probe.firstZero.answer s) := by
    rw [show d.reg 17#5 = _ from f.flag,pc'.answer]
  have h2 : d.reg 16#5 = mask (Probe.secondZero.answer s) := by
    rw [show d.reg 16#5 = c.reg 16#5 from f.stable 16#5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), show c.reg 16#5 = _ from r.flag,pb.answer]
  have h3 : d.reg 15#5 = mask (Probe.sameU.answer s) := by
    have remaining (s : CPU) : (probeResult .firstZero (probeResult .secondZero s)).reg 15#5 = s.reg 15#5 :=
      ((probe_effect .firstZero _).stable 15#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans
      ((probe_effect .secondZero s).stable 15#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    rw [show d.reg 15#5 = b.reg 15#5 from remaining b, show b.reg 15#5 = _ from q.flag,pa.answer]
  have h4 : d.reg 14#5 = mask (Probe.sameS.answer s) := by
    have x : b.reg 14#5 = a.reg 14#5 :=
      q.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have y : c.reg 14#5 = b.reg 14#5 :=
      r.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have z : d.reg 14#5 = c.reg 14#5 :=
      f.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact z.trans (y.trans (x.trans p.flag))
  exact ⟨((s1.append s2).append s3).append s4,pd,pos4,h1,h2,h3,h4⟩

end Crypto.BlsG1Add.Standard.RISCV64
