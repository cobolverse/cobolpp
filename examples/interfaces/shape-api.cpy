      *> The contract every shape program implements: CALL it with a
      *> SHAPE-IN and it fills in AREA-OUT.
       INTERFACE SHAPE-API.
       01 SHAPE-IN.
          05 DIM-A    PIC 9(3).
          05 DIM-B    PIC 9(3).
       01 AREA-OUT    PIC 9(7)V99.
       END INTERFACE.
