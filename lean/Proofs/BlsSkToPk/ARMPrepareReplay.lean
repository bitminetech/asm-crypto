import Proofs.BlsSkToPk.ARMPrepare
import Proofs.BlsSkToPk.ARMSetupEvents

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries series_events)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def generatorTrace (base sp : Address) :=
  setupEvents sp (base+56#64) 3 ++ pairEventsSeries 6 (base+68#64) sp (base+32128#64) (sp+32#64)

theorem generator_path {base : Address} {s : State} (pc : s.pc = base+56#64)
    (live : s.status = .Running) (code : (wrapper base).CodeLoaded s.mem)
    (grants : WordGrants s.mem (base+32128#64) (s.sp+32#64) 12)
    (complete : (generatorDone s).status = .Running) :
    LinkedExecution (imageAt base) s (generatorTrace base s.sp) (generatorDone s) := by
  let t := runDecoded generatorSetup s
  obtain ⟨fromPtr,toPtr,m,sp,next,ok,_⟩ := generator_start s
  have head := segment fragments.2.2.2.1 pc code (ok.trans live)
  rw [generatorSetup_events,pc] at head
  have atCopy : t.pc = base + 68#64 := by rw [next,pc,BitVec.add_assoc]; rfl
  have src : t.readReg64 .x11 = base+32128#64 := by rw [fromPtr,pc,BitVec.add_assoc]; rfl
  have data : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) (2*6) := by
    rw [src,toPtr,m]; exact grants
  have tail := segment fragments.2.2.2.2.1 atCopy (head.keeps_code code) complete
  have ev := series_events 6 t data
  rw [atCopy,src,toPtr,sp] at ev
  rw [copy_bytes.1,ev,← copy_bytes.1] at tail
  exact head.append tail

def oneTrace (base sp : Address) :=
  setupEvents sp (base+116#64) 3 ++ pairEventsSeries 3 (base+128#64) sp (base+31696#64) (sp+128#64)

theorem one_path {base : Address} {s : State} (pc : s.pc = base+116#64)
    (live : s.status = .Running) (code : (wrapper base).CodeLoaded s.mem)
    (grants : WordGrants s.mem (base+31696#64) (s.sp+128#64) 6)
    (complete : (oneDone s).status = .Running) :
    LinkedExecution (imageAt base) s (oneTrace base s.sp) (oneDone s) := by
  let t := runDecoded oneSetup s
  obtain ⟨fromPtr,toPtr,m,sp,next,ok,_⟩ := one_start s
  have head := segment fragments.2.2.2.2.2.1 pc code (ok.trans live)
  rw [oneSetup_events,pc] at head
  have atCopy : t.pc = base + 128#64 := by rw [next,pc,BitVec.add_assoc]; rfl
  have src : t.readReg64 .x11 = base+31696#64 := by rw [fromPtr,pc,BitVec.add_assoc]; rfl
  have data : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) (2*3) := by
    rw [src,toPtr,m]; exact grants
  have tail := segment fragments.2.2.2.2.2.2.1 atCopy (head.keeps_code code) complete
  have ev := series_events 3 t data
  rw [atCopy,src,toPtr,sp] at ev
  rw [copy_bytes.2,ev,← copy_bytes.2] at tail
  exact head.append tail

def prepareTrace (base sp : Address) :=
  generatorTrace base sp ++ oneTrace base sp ++ setupEvents sp (base + 152#64) 3

theorem prepare_path (s : State) (base : Address) (site : s.pc = base+56#64)
    (live : s.status = .Running) (code : (wrapper base).CodeLoaded s.mem)
    (c : Placement s.sp (base+32128#64) (base+31696#64))
    (xy : WordGrants s.mem (base+32128#64) (s.sp+32#64) 12)
    (z : WordGrants s.mem (base+31696#64) (s.sp+128#64) 6) :
    LinkedExecution (imageAt base) s (prepareTrace base s.sp) (prepared s) := by
  have h := c.part 32 96 (by decide) (by decide)
  have j := c.part 128 48 (by decide) (by decide)
  obtain ⟨_,st,l,next,_⟩ := generator_done s base site c.generator h.1 xy
    (fun p hit => c.awayGenerator p ⟨h.2 p hit.2,hit.1⟩)
  have first := generator_path site live code xy (l.trans live)
  have grants : WordGrants (generatorDone s).mem (base + 31696#64) ((generatorDone s).sp + 128#64) 6 := by
    rw [st]
    intro i hi
    exact ⟨keeps_read first _ _ (z i hi).1,keeps_write first _ _ (z i hi).2⟩
  obtain ⟨_,st',l',next',_⟩ := one_done (generatorDone s) base next c.oneValid
    (by rw [st]; exact j.1) grants (by rw [st]; exact fun p hit => c.awayOne p ⟨j.2 p hit.2,hit.1⟩)
  have second := one_path next (l.trans live) (first.keeps_code code) grants (l'.trans (l.trans live))
  rw [st] at second
  have both := first.append second
  have last := segment fragments.2.2.2.2.2.2.2.1 next' (both.keeps_code code)
    ((prepare s base site c xy z).live.trans live)
  rw [mulArgs_events,next',st',st] at last
  exact both.append last

end Crypto.BlsSkToPk.ARM64
