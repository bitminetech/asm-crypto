import Proofs.BlsSkToPk.X86Ready

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsSecretKey.X86_64 (Invocation observations)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

variable {base : Val} {a : Authority} {s t : Cpu}

def parsedState (base : Val) (s : Cpu) := secretOut (launch base s)

def parseTrace (base : Val) (s : Cpu) :=
  launchTrace s ++ observations (secretBase base) (s.regs.get .rdi)
    (layoutAt s).low ((layoutAt s).low - 8#64) (accepted (key s))

structure Decided (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = base + 35#64
  result : u.regs.get .rax = status (key s)
  stack : u.regs.get .rsp = (layoutAt s).low
  live : u.ms = none
  output : u.regs.get .rbp = s.regs.get .rsi
  memory : Parsed (key s) (layoutAt s) (byteView (launch base s).mem) (byteView u.mem)

theorem parse_path (r : ParserResources base a s)
    (pc : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (target : canonical (secretBase base) = true) :
    Both base a s (parseTrace base s) (parsedState base s) ∧
    Decided base s (parsedState base s) := by
  let t := launch base s
  have first := launch_path pc live r.space code rights target r.stackWrite
  have h : Launched base s t := launch_effect base s live
  have k := h.key_eq r.space r.valid r.inputAway
  let c := parserCall r h first
  have run : Both base a t (observations (secretBase base) (t.regs.get .rdi) (t.regs.get .rsi)
      (t.regs.get .rsp) (accepted (key t))) (secretOut t) :=
    secret_replay c (fun _ p => p.1) (fun _ p => p.1) (fun _ p => p.1)
  rw [h.input,h.scalar,h.stack,k] at run
  have linked : BlsSecretKey.X86_64.poolWords t t.rip = Crypto.Kzg.FrSub.modulusWords := by
    rw [show t.rip = secretBase base from h.pc]; exact h.modulus_eq r
  obtain ⟨pos,result,sp,l,output,m⟩ := secret_effect t h.live linked c.target c.returnCanonical c.keeps_link
  rw [h.scalar] at m
  rw [h.stack,BitVec.sub_add_cancel] at sp
  have v : (layoutAt s).scalar.Valid := r.space.extent 1888 32 (by change 1888 + 32 ≤ 2264; decide)
  exact ⟨first.append run,pos.trans h.return_eq,result.trans (congrArg status k),sp,l,
    output.trans h.output,parse_spec v k m⟩

theorem parse_public (base : Val) (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (ok : accepted (key s) = accepted (key t)) :
    parseTrace base s = parseTrace base t := by
  have stack : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  rw [parseTrace,parseTrace,launch_public live live' pc sp,stack,input,ok]

end Crypto.BlsSkToPk.X86_64
