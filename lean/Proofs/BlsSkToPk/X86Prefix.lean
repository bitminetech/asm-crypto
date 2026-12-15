import Proofs.BlsSkToPk.X86MulCaller

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {a : Authority} {base : Val} {s t : Cpu}


structure Prefix (base : Val) (a : Authority) (s : Cpu) : Prop where
  parser : ParserResources base a s
  pc : s.rip = base
  live : s.ms = none
  code : loaded instructions base s
  rights : CodeAuthority instructions base a
  secret : canonical (secretBase base) = true
  multiply : canonical (mulBase base) = true
  pools : Pools base s
  xy : WordGrants a (base+39320#64) ((layoutAt s).low+32#64) 12
  z : WordGrants a (base+38888#64) ((layoutAt s).low+128#64) 6

def prefixTrace (base : Val) (s : Cpu) := decisionTrace base s ++ mulTrace (decided base s)

theorem Prefix.gate (r : Prefix base a s) :
    Both base a s (decisionTrace base s) (decided base s) ∧ Selected base s (decided base s) :=
  gate_path r.parser r.pc r.live r.code r.rights r.secret

theorem prefix_run (r : Prefix base a s) (ok : accepted (key s) = true) :
    Both base a s (prefixTrace base s) (mulEntry base s) ∧ AtMul base s (mulEntry base s) := by
  obtain ⟨g,h⟩ := r.gate
  have valid := (g.standard s).keeps_code ⟨r.rights.code,r.rights.separate⟩ r.code
  obtain ⟨q,k⟩ := mul_launch r.parser r.live h ok r.pools valid r.rights r.multiply
    (by rw [h.stack];exact r.xy) (by rw [h.stack];exact r.z)
  exact ⟨g.append q,k⟩

theorem prefix_public {b : Authority} (r : Prefix base a s) (w : Prefix base b t)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi) :
    prefixTrace base s = prefixTrace base t := by
  have x := r.gate.2
  have y := w.gate.2
  have start : Starts base (decided base s) := ⟨x.live,by rw [x.pc,destination,ok];rfl,by
    rw [x.stack];exact r.parser.space.placement r.pools.xyValid r.pools.oneValid r.pools.gx r.pools.oz⟩
  have start' : Starts base (decided base t) := ⟨y.live,by rw [y.pc,destination,ok'];rfl,by
    rw [y.stack];exact w.parser.space.placement w.pools.xyValid w.pools.oneValid w.pools.gx w.pools.oz⟩
  have ck := staging (launch_effect base s r.live) r.parser.space r.pools x ok
  have dk := staging (launch_effect base t w.live) w.parser.space w.pools y ok'
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  have pp := prepare_public (a := a) (b := b) start start' (by rw [x.stack,y.stack,low])
    (by rw [x.stack];exact r.xy) (by rw [y.stack];exact w.xy)
  rw [prefixTrace,prefixTrace,decisionTrace,decisionTrace,
    parse_public base r.live w.live (r.pc.trans w.pc.symm) sp input (ok.trans ok'.symm),
    mulTrace,mulTrace,pp,Child.events,Child.events,ck.stack,dk.stack,ck.pc,dk.pc,low]

end Crypto.BlsSkToPk.X86_64
