/-
  LeanPqc.Falcon.NttRoots
  ZETAS and INV_ZETAS for the Falcon-512 NTT.
  ZETAS[k] = psi^(bitrev9(k)) mod q, psi=49, q=12289.
  INV_ZETAS[k] = psi_inv^(bitrev9(k)) mod q, psi_inv=1254, q=12289.

  Packed 4 x u16 per UInt64 (z0 | z1<<16 | z2<<32 | z3<<48) in a balanced
  depth-7 binary search tree (128 leaves). Each lookup takes 7 comparisons
  and returns 4 consecutive twiddle factors at once.
-/
set_option maxRecDepth 2048

namespace LeanPqc.Falcon.NttRoots

/-- Return 4 packed forward NTT twiddle factors for indices 4*idx .. 4*idx+3 (idx in 0..127). -/
def zetaPack4 (idx : UInt64) : UInt64 :=
  if idx < 64 then
    if idx < 32 then
      if idx < 16 then
        if idx < 8 then
          if idx < 4 then
            if idx < 2 then
              if idx < 1 then
                0x0FCB1BE72A3A0001
              else
                0x1FDB166802D22AE8
            else
              if idx < 3 then
                0x0E25261022510DD6
              else
                0x16E40C7B04BC2993
          else
            if idx < 6 then
              if idx < 5 then
                0x2C4C25C00A4F1D2C
              else
                0x2549244324622DCE
            else
              if idx < 7 then
                0x16C4139F1E121660
              else
                0x05471C8F19702301
        else
          if idx < 12 then
            if idx < 10 then
              if idx < 9 then
                0x2CEB2C462B6F090F
              else
                0x2AD313DE0BC62380
            else
              if idx < 11 then
                0x0E8023C2254612EE
              else
                0x270B2BDB222012C5
          else
            if idx < 14 then
              if idx < 13 then
                0x2C191F212FB00C13
              else
                0x093E24161CE1246E
            else
              if idx < 15 then
                0x2531299E1F622B68
              else
                0x2D2B1DFE28C42F75
      else
        if idx < 24 then
          if idx < 20 then
            if idx < 18 then
              if idx < 17 then
                0x19861218112404EC
              else
                0x06A00594014E097A
            else
              if idx < 19 then
                0x0CA902D9232807DD
              else
                0x27D81C1D0CD40B41
          else
            if idx < 22 then
              if idx < 21 then
                0x218629221BC62193
              else
                0x1F7A260D2E9E0D36
            else
              if idx < 23 then
                0x1A5B00910D830E35
              else
                0x18EA1CE720A52556
        else
          if idx < 28 then
            if idx < 26 then
              if idx < 25 then
                0x000903FE01E024E7
              else
                0x0220169F0153265D
            else
              if idx < 27 then
                0x1C841B2E10B62978
              else
                0x2624056522011FB0
          else
            if idx < 30 then
              if idx < 29 then
                0x1687033B215D2C48
              else
                0x1C360895007609AC
            else
              if idx < 31 then
                0x095C116423210F6D
              else
                0x1B030B1500821EFF
    else
      if idx < 48 then
        if idx < 40 then
          if idx < 36 then
            if idx < 34 then
              if idx < 33 then
                0x2BD61C1401BA0961
              else
                0x0EC2210803050186
            else
              if idx < 35 then
                0x164224A112FD0162
              else
                0x2BEC0B2B26501394
          else
            if idx < 38 then
              if idx < 37 then
                0x1C2506601CEC03F9
              else
                0x2A61214E2407001B
            else
              if idx < 39 then
                0x1FD2126A00F20601
              else
                0x2DE0139B0E78258B
        else
          if idx < 44 then
            if idx < 42 then
              if idx < 41 then
                0x1F4513E0139303EA
              else
                0x2C96213D29BA1C91
            else
              if idx < 43 then
                0x0BAB17860E3E267C
              else
                0x268B186A277625FB
          else
            if idx < 46 then
              if idx < 45 then
                0x1DDC2E6D085F2BD8
              else
                0x0CB02B4A149D0490
            else
              if idx < 47 then
                0x094D1ABD200101ED
              else
                0x077805622E4E1F10
      else
        if idx < 56 then
          if idx < 52 then
            if idx < 50 then
              if idx < 49 then
                0x1CCA2F900F4B0876
              else
                0x11552FFE0C4D2F61
            else
              if idx < 51 then
                0x0A9014AB134A0E34
              else
                0x2910067F1DD32A6F
          else
            if idx < 54 then
              if idx < 53 then
                0x233A0FD906990D24
              else
                0x1114087E1EC324E2
            else
              if idx < 55 then
                0x0A550FD527001C4F
              else
                0x05CC1CE22525144B
        else
          if idx < 60 then
            if idx < 58 then
              if idx < 57 then
                0x2468207725832352
              else
                0x0DB614D40B3126BF
            else
              if idx < 59 then
                0x0C72151F27B3065E
              else
                0x2031273824BD2B80
          else
            if idx < 62 then
              if idx < 61 then
                0x23C11BBA22B926A2
              else
                0x00F30BC8029F2449
            else
              if idx < 63 then
                0x0608277F01A41A4A
              else
                0x01DC0DCB13290F91
  else
    if idx < 96 then
      if idx < 80 then
        if idx < 72 then
          if idx < 68 then
            if idx < 66 then
              if idx < 65 then
                0x05CB171B04EF0031
              else
                0x18CB29D22A30263D
            else
              if idx < 67 then
                0x150728EA015E05E8
              else
                0x118D237F27F814F9
          else
            if idx < 70 then
              if idx < 69 then
                0x0A5F199A1915254F
              else
                0x02D300AE069D2440
            else
              if idx < 71 then
                0x0B6D015B2154284A
              else
                0x129207422E57230E
        else
          if idx < 76 then
            if idx < 74 then
              if idx < 73 then
                0x28CE093910130BD6
              else
                0x22380D6A00DA0B5C
            else
              if idx < 75 then
                0x267217FE02400F7B
              else
                0x28F424BF27FE07A2
          else
            if idx < 78 then
              if idx < 77 then
                0x009C253220800F97
              else
                0x14D5281216F408E9
            else
              if idx < 79 then
                0x2E3C171401A20EBC
              else
                0x050D1D801D5B1535
      else
        if idx < 88 then
          if idx < 84 then
            if idx < 82 then
              if idx < 81 then
                0x028C168617D30127
              else
                0x249A214F0FED2051
            else
              if idx < 83 then
                0x2C4D2B872A850145
              else
                0x2030217104871766
          else
            if idx < 86 then
              if idx < 85 then
                0x0A842F5910CA0D01
              else
                0x063A28571C0F1749
            else
              if idx < 87 then
                0x2B511BC126061817
              else
                0x14B1181A0F740550
        else
          if idx < 92 then
            if idx < 90 then
              if idx < 89 then
                0x01B9039A2BDF2012
              else
                0x081E045810E207A6
            else
              if idx < 91 then
                0x052723B302C50FCE
              else
                0x2CBE1850220F1090
          else
            if idx < 94 then
              if idx < 93 then
                0x2FC10E4802AB099B
              else
                0x263A247D169629E3
            else
              if idx < 95 then
                0x1A932413292E23CE
              else
                0x1B780EFA18E21EB0
    else
      if idx < 112 then
        if idx < 104 then
          if idx < 100 then
            if idx < 98 then
              if idx < 97 then
                0x23CA1FB824991B88
              else
                0x0313226703F21AA5
            else
              if idx < 99 then
                0x228C12AC125A13C1
              else
                0x2800133005292F41
          else
            if idx < 102 then
              if idx < 101 then
                0x22F9185A190F02A5
              else
                0x0C662FCD2533052B
            else
              if idx < 103 then
                0x171226382E52062B
              else
                0x27B2009724EA0F75
        else
          if idx < 108 then
            if idx < 106 then
              if idx < 105 then
                0x2C160DCC2F102FC7
              else
                0x18892C8C1C7007A4
            else
              if idx < 107 then
                0x2BB0008E19D00D95
              else
                0x10742C320D6E24E5
          else
            if idx < 110 then
              if idx < 109 then
                0x16FE12AE1A27242C
              else
                0x2DA408FE01F81F8C
            else
              if idx < 111 then
                0x17B40E1220112E5C
              else
                0x1DF117BD0CBF21F1
      else
        if idx < 120 then
          if idx < 116 then
            if idx < 114 then
              if idx < 113 then
                0x128D1A601D4C1E8E
              else
                0x21342F6E1AB11161
            else
              if idx < 115 then
                0x258604A6211717E6
              else
                0x2BE71E4915450F14
          else
            if idx < 118 then
              if idx < 117 then
                0x2DF70879234313D7
              else
                0x14C3201613341F1D
            else
              if idx < 119 then
                0x1A3B07B526D92B03
              else
                0x2C0717252BF02247
        else
          if idx < 124 then
            if idx < 122 then
              if idx < 121 then
                0x07C306A60DED028E
              else
                0x2FC90C7F14561A68
            else
              if idx < 123 then
                0x21C61ADA191B17F8
              else
                0x2941019018081354
          else
            if idx < 126 then
              if idx < 125 then
                0x17CD0E7E154614DB
              else
                0x2E83013C206D01D4
            else
              if idx < 127 then
                0x07820F2720632810
              else
                0x2B1B03CD1AC62AB2

/-- Return 4 packed inverse NTT twiddle factors for indices 4*idx .. 4*idx+3 (idx in 0..127). -/
def invZetaPack4 (idx : UInt64) : UInt64 :=
  if idx < 64 then
    if idx < 32 then
      if idx < 16 then
        if idx < 8 then
          if idx < 4 then
            if idx < 2 then
              if idx < 1 then
                0x141A203605C70001
              else
                0x05192D2F19991026
            else
              if idx < 3 then
                0x066E2B452386191D
              else
                0x222B0DB009F121DC
          else
            if idx < 6 then
              if idx < 5 then
                0x0D00169113722ABA
              else
                0x19A111EF1C62193D
            else
              if idx < 7 then
                0x02330B9F0BBE0AB8
              else
                0x12D525B20A4103B5
        else
          if idx < 12 then
            if idx < 10 then
              if idx < 9 then
                0x008C073D120302D6
              else
                0x0499109F06630AD0
            else
              if idx < 11 then
                0x0B9313200BEB26C3
              else
                0x23EE005110E003E8
          else
            if idx < 14 then
              if idx < 13 then
                0x1D3C0DE1042608F6
              else
                0x1D130ABB0C3F2181
            else
              if idx < 15 then
                0x0C81243B1C23052E
              else
                0x26F2049203BB0316
      else
        if idx < 24 then
          if idx < 20 then
            if idx < 18 then
              if idx < 17 then
                0x11022F7F24EC14FE
              else
                0x20940CE01E9D26A5
            else
              if idx < 19 then
                0x26552F8B276C13CB
              else
                0x03B90EA42CC6197A
          else
            if idx < 22 then
              if idx < 21 then
                0x10510E002A9C09DD
              else
                0x06891F4B14D3137D
            else
              if idx < 23 then
                0x09A42EAE19622DE1
              else
                0x0B1A2E212C032FF8
        else
          if idx < 28 then
            if idx < 26 then
              if idx < 25 then
                0x0AAB0F5C131A1717
              else
                0x21CC227E2F7015A6
            else
              if idx < 27 then
                0x22CB016309F41087
              else
                0x0E6E143B06DF0E7B
          else
            if idx < 30 then
              if idx < 29 then
                0x24C0232D13E40829
              else
                0x28240CD92D282358
            else
              if idx < 31 then
                0x26872EB32A6D2961
              else
                0x2B151EDD1DE9167B
    else
      if idx < 48 then
        if idx < 40 then
          if idx < 36 then
            if idx < 34 then
              if idx < 33 then
                0x20701CD822362E25
              else
                0x15B72E5D088229F9
            else
              if idx < 35 then
                0x0BB82D6224392F0E
              else
                0x095F0D4814470C40
          else
            if idx < 38 then
              if idx < 37 then
                0x04810B4408C90FD0
              else
                0x29A3084E1AE2238F
            else
              if idx < 39 then
                0x094224D01B2D224B
              else
                0x0CAF0A7E0F8A0B99
        else
          if idx < 44 then
            if idx < 42 then
              if idx < 41 then
                0x1BB60ADC131F2A35
              else
                0x13B20901202C25AC
            else
              if idx < 43 then
                0x0B1F113E27831EED
              else
                0x22DD296820280CC7
          else
            if idx < 46 then
              if idx < 45 then
                0x0592122E298206F1
              else
                0x21CD1CB71B562571
            else
              if idx < 47 then
                0x00A023B400031EAC
              else
                0x278B20B600711337
      else
        if idx < 56 then
          if idx < 52 then
            if idx < 50 then
              if idx < 49 then
                0x10F101B32A9F2889
              else
                0x2E141000154426B4
            else
              if idx < 51 then
                0x2B711B6404B72351
              else
                0x042927A201941225
          else
            if idx < 54 then
              if idx < 53 then
                0x0A06088B17970976
              else
                0x098521C3187B2456
            else
              if idx < 55 then
                0x137006470EC4036B
              else
                0x2C171C6E1C2110BC
        else
          if idx < 60 then
            if idx < 58 then
              if idx < 57 then
                0x0A7621891C660221
              else
                0x2A002F0F1D97102F
            else
              if idx < 59 then
                0x2FE60BFA0EB305A0
              else
                0x2C08131529A113DC
          else
            if idx < 62 then
              if idx < 61 then
                0x1C6D09B124D60415
              else
                0x2E9F1D040B6019BF
            else
              if idx < 63 then
                0x2E7B2CFC0EF9213F
              else
                0x26A02E4713ED042B
  else
    if idx < 96 then
      if idx < 80 then
        if idx < 72 then
          if idx < 68 then
            if idx < 66 then
              if idx < 65 then
                0x054F153B2C3404E6
              else
                0x07F10F9E20DA287F
            else
              if idx < 67 then
                0x2E2D0F942EC5017E
              else
                0x1B261ABB21831834
          else
            if idx < 70 then
              if idx < 69 then
                0x1CAD17F92E7106C0
              else
                0x180916E615270E3B
            else
              if idx < 71 then
                0x15991BAB23820038
              else
                0x2D732214295B283E
        else
          if idx < 76 then
            if idx < 74 then
              if idx < 73 then
                0x0DBA041118DC03FA
              else
                0x04FE0928284C15C6
            else
              if idx < 75 then
                0x10E41CCD0FEB1B3E
              else
                0x1C2A0CBE2788020A
          else
            if idx < 78 then
              if idx < 77 then
                0x20ED1ABC11B8041A
              else
                0x181B0EEA2B5B0A7B
            else
              if idx < 79 then
                0x1EA0155000930ECD
              else
                0x117312B515A11D74
      else
        if idx < 88 then
          if idx < 84 then
            if idx < 82 then
              if idx < 81 then
                0x0E10234218441210
              else
                0x01A50FF021EF184D
            else
              if idx < 83 then
                0x10752E092703025D
              else
                0x0BD515DA1D531903
          else
            if idx < 86 then
              if idx < 85 then
                0x0B1C229303CF1F8D
              else
                0x226C16312F730451
            else
              if idx < 87 then
                0x285D139103751778
              else
                0x003A00F1223503EB
        else
          if idx < 92 then
            if idx < 90 then
              if idx < 89 then
                0x208C0B172F6A084F
              else
                0x29D601AF09C918EF
            else
              if idx < 91 then
                0x2AD60ACE0034239B
              else
                0x2D5C16F217A70D08
          else
            if idx < 94 then
              if idx < 93 then
                0x00C02AD81CD10801
              else
                0x1C401DA71D550D75
            else
              if idx < 95 then
                0x155C2C0F0D9A2CEE
              else
                0x14790B6810490C37
    else
      if idx < 112 then
        if idx < 104 then
          if idx < 100 then
            if idx < 98 then
              if idx < 97 then
                0x1151171F21071489
              else
                0x0C3306D30BEE156E
            else
              if idx < 99 then
                0x061E196B0B8409C7
              else
                0x26662D5621B90040
          else
            if idx < 102 then
              if idx < 101 then
                0x1F710DF217B10343
              else
                0x20332D3C0C4E2ADA
            else
              if idx < 103 then
                0x285B1F1F2BA927E3
              else
                0x0FEF04222C672E48
        else
          if idx < 108 then
            if idx < 106 then
              if idx < 105 then
                0x2AB1208D17E71B50
              else
                0x17EA09FB144004B0
            else
              if idx < 107 then
                0x18B813F207AA29C7
              else
                0x23001F3700A8257D
          else
            if idx < 110 then
              if idx < 109 then
                0x189B2B7A0E900FD1
              else
                0x2EBC057C047A03B4
            else
              if idx < 111 then
                0x0FB020140EB20B67
              else
                0x2EDA182E197B2D75
      else
        if idx < 120 then
          if idx < 116 then
            if idx < 114 then
              if idx < 113 then
                0x1ACC12A612812AF4
              else
                0x21452E5F18ED01C5
            else
              if idx < 115 then
                0x2718190D07EF1B2C
              else
                0x206A0F810ACF2F65
          else
            if idx < 118 then
              if idx < 117 then
                0x285F08030B42070D
              else
                0x20862DC11803098F
            else
              if idx < 119 then
                0x24A52F2722970DC9
              else
                0x242B1FEE26C80733
        else
          if idx < 124 then
            if idx < 122 then
              if idx < 121 then
                0x0CF301AA28BF1D6F
              else
                0x07B70EAD2EA62494
            else
              if idx < 123 then
                0x0BC129642F532D2E
              else
                0x0AB216EC166725A2
          else
            if idx < 126 then
              if idx < 125 then
                0x1B0808090C821E74
              else
                0x2A192EA307171AFA
            else
              if idx < 127 then
                0x09C405D1062F1736
              else
                0x2FD02B1218E62A36

/-- Single forward NTT twiddle factor ZETAS[k] (k in 0..511). -/
@[inline] def zeta (k : UInt64) : UInt64 :=
  (zetaPack4 (k >>> 2) >>> ((k &&& 3) <<< 4)) &&& 0xFFFF

/-- Single inverse NTT twiddle factor INV_ZETAS[k] (k in 0..511). -/
@[inline] def invZeta (k : UInt64) : UInt64 :=
  (invZetaPack4 (k >>> 2) >>> ((k &&& 3) <<< 4)) &&& 0xFFFF

end LeanPqc.Falcon.NttRoots
