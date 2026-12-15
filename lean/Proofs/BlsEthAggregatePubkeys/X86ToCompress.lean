import Proofs.BlsEthAggregatePubkeys.X86Decision

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses leaWord)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.BlsFpMul.X86_64 (readLimbs)
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

theorem compressArgs_grants (a : Authority) (s : Cpu) : DataGrants a compressArgs s := by
  rw [compressArgs_bytes]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem compressArgs_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace compressArgs s = parentTrace compressArgs t := by
  simp (config := {decide := true}) [compressArgs_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses]

theorem success_grants (a : Authority) (s : Cpu) : DataGrants a success s := by
  rw [success_bytes]
  exact ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem success_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace success s = parentTrace success t := by
  simp (config := {decide := true}) [success_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

structure Post (s : Cpu) (m : Mem) : Prop where
  value : ∀ bytes, reference (list s) = .ok bytes → (readLimbs m (output s).base).bytes = bytes
  failure : status (list s) ≠ 0#64 → ∀ p, (output s).Contains p → m.read p = s.mem.read p

structure Result (s t : Cpu) : Prop where
  status : t.regs.get .rax = BlsEthAggregatePubkeys.status (list s)
  post : Post s t.mem
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

structure Exit (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+52#64
  stack : t.regs.get .rsp = (layoutAt s).low
  live : t.ms = none
  result : t.regs.get .rax = status (list s)
  post : Post s t.mem
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.read p = (launch base s).mem.read p

structure Passed (base : Val) (s t : Cpu) extends Selected base s t where
  ok : status (list s) = 0#64

variable {adx : Bool} {base : Val} {s t x y : Cpu} {a : Authority}

theorem Passed.start (h : Passed base s t) : t.rip = base+34#64 := by
  rw [h.pc,destination,if_pos h.ok]

theorem rejected (r : Resources adx base a s) (h : Selected base s t)
    (bad : status (list s) ≠ 0#64) : Exit base s t := by
  refine ⟨by rw [h.pc,destination,if_neg bad],h.stack,h.live,h.result,⟨?_,?_⟩,h.saved⟩
  · intro bytes value
    exact False.elim (bad (by rw [status,value];rfl))
  · exact fun _ p hit => h.frame p (fun inside => r.outputAway p hit (.inr inside))

def compressEntry (base : Val) (x : Cpu) := Child.compress.entered base (execute compressArgs x)
def compressTrace (x : Cpu) := parentTrace compressArgs x ++ Child.compress.events (execute compressArgs x)

structure AtCompress (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = compressBase base
  link : t.mem.readSize .q (t.regs.get .rsp) = base+47#64
  stack : t.regs.get .rsp = (layoutAt s).low-8#64
  live : t.ms = none
  output : t.regs.get .rsi = s.regs.get .rsi
  input : t.regs.get .rdi = (layoutAt s).low
  valid : BlsG1Neg.Valid (BlsG1Double.readPoint (byteView t.mem) (t.regs.get .rdi))
  value : reference (list s) = .ok (BlsG1Compress.reference (BlsG1Double.readPoint (byteView t.mem) (t.regs.get .rdi)))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.read p = s.mem.read p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.read p = (launch base s).mem.read p

theorem to_compress (r : Resources adx base a s) (h : Passed base s x)
    (code : loaded instructions base x) (canonicalTarget : canonical (compressBase base) = true) :
    LinkedReplay (mainFamily base) a x (compressTrace x) (compressEntry base x) ∧ AtCompress base s (compressEntry base x) := by
  have g := r.good
  have args := fragments.2.2.2.1
  obtain ⟨i,o,m,l,k,v⟩ := compressArgs_effect x h.live
  have fst := fragment_replay args h.start code r.rights (compressArgs_grants _ _) v
  have pc : (execute compressArgs x).rip = base+BitVec.ofNat 64 Child.compress.site := by
    rw [k,h.start,BitVec.add_assoc];rfl
  have tail := Child.compress.replay pc v canonicalTarget
    (fst.keeps_code ⟨r.rights.code,r.rights.separate⟩ code) r.rights
    (by rw [l,h.stack];exact slot_write g r.stackWrite)
  obtain ⟨pos,sp,d,f,_,_,_,_,mem,live⟩ := Child.compress.effect base (execute compressArgs x)
  rw [m,l,h.stack] at mem
  rw [l,h.stack] at sp
  have inp := d.trans (i.trans h.stack)
  change (compressEntry base x).regs.get .rdi = _ at inp
  have fit : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have slot : (linkSlot s).Valid := g.extent 3000 8 (by change _ ≤ 3208;decide)
  have keep (p : Val) (away : ¬(linkSlot s).Contains p) : (compressEntry base x).mem.read p = x.mem.read p := by
    have delta := Crypto.ARM64.Imported.caller_outside_delta _ slot p away
    rw [link_eq] at delta
    unfold compressEntry
    rw [mem,Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ delta]
  obtain ⟨p,ok⟩ := accepted (list s) h.ok
  have pv : pointValue (byteView (compressEntry base x).mem) ((compressEntry base x).regs.get .rdi) = coordinates p := by
      rw [inp]
      have ft : 3008+144 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
      have eq : pointRegion (layoutAt s).low = (layoutAt s).part 3008 144 := (layoutAt s).accumulator_eq.symm
      refine (Crypto.BlsG1Add.Standard.X86_64.point_agrees _ (byteView x.mem) _ ?_ ?_).trans (h.value p ok)
      · rw [eq];exact g.extent _ _ ft
      · intro p hit
        rw [eq] at hit
        have a := keep p (fun z => g.separate 3000 8 _ _ (by decide) ft p ⟨z,hit⟩)
        simp only [byteView,Arm64.Memory.ofFn,a]
  have z := compress_point ok pv
  refine ⟨fst.append tail,⟨pos,?_,sp,live.trans v,f.trans (o.trans h.output),inp,?_,?_,?_,?_⟩⟩
  · unfold compressEntry
    rw [mem,sp,readSize_writeSize_q];rfl
  · exact z.1
  · exact z.2
  · exact fun p away => (keep p (fun z => away (g.inside 3000 8 (by change _ ≤ 3208;decide) p z))).trans (h.frame p away)
  · exact fun p hit => (keep p (fun z => g.separate 3000 8 _ _ (by decide) fit p ⟨z,hit⟩)).trans (h.saved p hit)

theorem compress_public (h : Passed base s x) (k : Passed base t y)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : compressTrace x = compressTrace y := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  obtain ⟨_,_,_,l,m,_⟩ := compressArgs_effect x h.live
  obtain ⟨_,_,_,u,v,_⟩ := compressArgs_effect y k.live
  rw [compressTrace,compressTrace,compressArgs_public h.live k.live (h.start.trans k.start.symm),
    Child.events,Child.events,l,u,m,v,h.start,k.start,h.stack,k.stack,low]

end Crypto.BlsEthAggregatePubkeys.X86_64
